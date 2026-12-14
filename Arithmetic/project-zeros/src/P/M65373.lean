module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w647763
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
  [MulAction.IsPretransitive G I]

theorem w720361 [Fintype G] (i z : I) :
    #{g : G | g • i = z} * Fintype.card I = Fintype.card G := by
  classical
  have h : ∀ y, #{g : G | g • i = y} = #{g : G | g • i = z} := fun y => by
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G z y
    exact card_equiv (Equiv.mulLeft a⁻¹) fun g => by simp [mul_smul, inv_smul_eq_iff]
  calc _ = ∑ y : I, #{g : G | g • i = y} := by
        rw [sum_congr rfl fun y _ => h y, sum_const, card_univ, smul_eq_mul, mul_comm]
    _ = _ := (card_eq_sum_card_fiberwise (f := (· • i)) fun _ _ => mem_univ _).symm

theorem w619715 [Fintype G] (B : I → Finset I) :
    ∃ g : G, Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i) := by
  classical
  have key : ∀ i, Fintype.card I * #{g : G | g • i ∈ B i} = Fintype.card G * #(B i) := by
    intro i
    have : #{g : G | g • i ∈ B i} = ∑ z ∈ B i, #{g : G | g • i = z} := by
      simp only [card_filter]; rw [sum_comm]; simp
    rw [this, mul_sum]
    simp_rw [mul_comm (Fintype.card I), w720361]
    simp [mul_comm]
  have swap : ∑ g : G, #{i | g • i ∈ B i} = ∑ i, #{g : G | g • i ∈ B i} := by
    simp only [card_filter]; exact sum_comm
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le univ_nonempty
    (f := fun g : G => Fintype.card I * #{i | g • i ∈ B i}) (g := fun _ => ∑ i, #(B i)) (by
      rw [← mul_sum, swap, mul_sum, sum_const, card_univ, smul_eq_mul, mul_sum]; simp [key])
  exact ⟨g, hg⟩

theorem w200261 (B : I → Finset I) :
    ∃ g : G, Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i) := by
  classical
  let H := (MulAction.toPermHom G I).range
  have : MulAction.IsPretransitive H I := ⟨fun x y => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact ⟨⟨_, MonoidHom.mem_range.2 ⟨g, rfl⟩⟩, rfl⟩⟩
  have := Fintype.ofFinite H
  obtain ⟨⟨_, hh⟩, hg⟩ := w619715 (G := H) B
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.1 hh
  exact ⟨g, hg⟩

variable (G I) in
theorem w768550 [Nonempty I] (m : ℕ) :
    ∃ w : ℕ → G, ∀ j < m, #{i : I | ∃ j' < j, w j' • i = w j • i} ≤ j := by
  classical
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨g, hg⟩ := w200261 (G := G) fun i : I => (range m).image fun j => w j • i
    have hm : #{i : I | g • i ∈ (range m).image fun j => w j • i} ≤ m := by
      refine le_of_mul_le_mul_left (hg.trans ?_) Fintype.card_pos
      calc _ ≤ ∑ _ : I, m := sum_le_sum fun i _ => card_image_le.trans (card_range m).le
        _ = _ := by simp [mul_comm]
    have e : ∀ j' < m, Function.update w m g j' = w j' := fun j' h =>
      Function.update_of_ne h.ne _ _
    refine ⟨Function.update w m g, fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | hj
    · convert hw j hj using 2
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact exists_congr fun j' => and_congr_right fun hj' => by
        rw [e _ (hj'.trans hj), e _ hj]
    · rw [hj]
      convert hm using 2
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range, Function.update_self]
      exact exists_congr fun j' => and_congr_right fun hj' => by rw [e _ hj']

variable (G I) in
theorem w462241 [Nonempty I] : ∃ (m : ℕ) (w : Fin m → G) (A : Fin m → Finset I),
    Fintype.card I ≤ 2 * m ∧ m ≤ Fintype.card I ∧ (∀ j, 2 * #(A j)ᶜ ≤ Fintype.card I) ∧
      ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j' := by
  classical
  obtain ⟨w, hw⟩ := w768550 G I ((Fintype.card I + 1) / 2)
  have := Fintype.card_pos (α := I)
  refine ⟨(Fintype.card I + 1) / 2, fun j => w j,
    fun j => ({i | ∃ j' < (j : ℕ), w j' • i = w j • i} : Finset I)ᶜ, by omega, by omega,
    fun j => ?_, fun j j' i hj hj' h => ?_⟩
  · have := hw j j.2
    have := j.2
    simp only [compl_compl]
    omega
  · simp only [mem_compl, mem_filter, mem_univ, true_and, not_exists, not_and] at hj hj'
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd h (hj' j hl)
    · rfl
    · exact absurd h.symm (hj j' hl)

variable (G) in
theorem w214825 [Nonempty I] {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) (R : ℕ) :
    ∃ g : Fin R → G, 2 ^ R * #{i : I | ∀ k, g k • i ∉ A} ≤ Fintype.card I := by
  classical
  induction R with
  | zero => exact ⟨1, by simp⟩
  | succ R ih =>
    obtain ⟨g, hg⟩ := ih
    set C : Finset I := {i | ∀ k, g k • i ∉ A}
    obtain ⟨h, hh⟩ := w200261 (G := G) fun i : I => if i ∈ C then Aᶜ else ∅
    refine ⟨Fin.cons h g, ?_⟩
    have e : #{i : I | ∀ k, (Fin.cons h g : Fin (R + 1) → G) k • i ∉ A} =
        #{i | h • i ∈ if i ∈ C then Aᶜ else ∅} := by
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, C]
      split_ifs with hi
      · simp [hi]
      · exact iff_of_false (fun h' => hi h'.2) (by simp)
    have hs : ∑ i, #(if i ∈ C then Aᶜ else ∅) = #C * #Aᶜ := by
      simp [apply_ite Finset.card, sum_ite_mem]
    rw [← e, hs] at hh
    have h2 : 2 * #{i : I | ∀ k, (Fin.cons h g : Fin (R + 1) → G) k • i ∉ A} ≤ #C :=
      le_of_mul_le_mul_left (by nlinarith [Nat.mul_le_mul_left #C hA]) Fintype.card_pos
    calc _ = 2 ^ R * (2 * #{i : I | ∀ k, (Fin.cons h g : Fin (R + 1) → G) k • i ∉ A}) := by
          ring
      _ ≤ 2 ^ R * #C := Nat.mul_le_mul_left _ h2
      _ ≤ _ := hg

variable (G) in
theorem w575774 [Nonempty I] {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) : ∃ (g : Fin R → G) (κ : I → Fin R), ∀ i, g (κ i) • i ∈ A := by
  classical
  obtain ⟨g, hg⟩ := w214825 G hA R
  have h0 : #{i : I | ∀ k, g k • i ∉ A} = 0 := by
    by_contra h
    have := Nat.le_mul_of_pos_right (2 ^ R) (Nat.pos_of_ne_zero h)
    linarith
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  simp only [mem_univ, forall_const, not_forall, not_not] at h0
  choose κ hκ using h0
  exact ⟨g, κ, hκ⟩

end w357961.v174784.w647763
