module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w647763
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I] [MulAction.IsPretransitive G I]

theorem w720361 [Fintype G] (i z : I) :
    #{g : G | g • i = z} * Fintype.card I = Fintype.card G := by
  have w118672 : ∀ z' : I, #{g : G | g • i = z'} = #{g : G | g • i = z} := by
    intro z'
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G z' z
    refine card_bij (fun g _ => a * g) ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg, ha]
    · intro g _ g' _ h
      exact mul_left_cancel h
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      refine ⟨a⁻¹ * g, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [mul_smul, hg, ← ha, inv_smul_smul]
  have total := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset I))
    (f := fun g => g • i) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_univ] at total
  rw [total, sum_congr rfl fun z' _ => w118672 z', sum_const, card_univ, smul_eq_mul, mul_comm]

theorem w619715 [Fintype G] (B : I → Finset I) :
    ∃ g : G, Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i) := by
  have count : ∀ i, Fintype.card I * #{g : G | g • i ∈ B i} = Fintype.card G * #(B i) := by
    intro i
    have := card_eq_sum_card_fiberwise (s := ({g : G | g • i ∈ B i} : Finset G)) (t := B i)
      (f := fun g => g • i) (fun g hg => by simpa using hg)
    rw [this, mul_sum, mul_comm (Fintype.card G), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    rw [mul_comm, ← w720361 (G := G) i z, filter_filter]
    congr 2
    ext g
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hz
  have swap : ∑ g : G, #{i | g • i ∈ B i} = ∑ i, #{g : G | g • i ∈ B i} := by
    simp only [card_filter]
    exact sum_comm
  have total : ∑ g : G, Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ _g : G, ∑ i, #(B i) := by
    rw [← mul_sum, swap, mul_sum, sum_congr rfl fun i _ => count i, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨g, hg⟩

theorem w200261 (B : I → Finset I) : ∃ g : G, Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i) := by
  classical
  let H := (MulAction.toPermHom G I).range
  have : MulAction.IsPretransitive H I := ⟨fun i z => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G i z
    exact ⟨⟨_, g, rfl⟩, hg⟩⟩
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := w619715 (G := H) B
  exact ⟨g, hg⟩

variable (G I) in
theorem w768550 [Nonempty I] (m : ℕ) :
    ∃ w : ℕ → G, ∀ j < m, #{i : I | ∃ j' < j, w j' • i = w j • i} ≤ j := by
  induction m with
  | zero => exact ⟨fun _ => 1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨g, hg⟩ := w200261 (G := G) fun i : I => (range m).image fun j' => w j' • i
    have hsum : ∑ i : I, #((range m).image fun j' => w j' • i) ≤ Fintype.card I * m := by
      rw [← card_univ, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i _ => card_image_le.trans (card_range m).le
    have hg' := Nat.le_of_mul_le_mul_left (hg.trans hsum) Fintype.card_pos
    refine ⟨Function.update w m g, fun j hj => ?_⟩
    have w570199 : ∀ j' < j, Function.update w m g j' = w j' := fun j' h => Function.update_of_ne (by omega) ..
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h | rfl
    · refine le_trans (le_of_eq ?_) (hw j h)
      congr 1
      refine filter_congr fun i _ => exists_congr fun j' => and_congr_right fun h' => ?_
      rw [w570199 j' h', Function.update_of_ne h.ne]
    · refine le_trans (le_of_eq ?_) hg'
      congr 1
      refine filter_congr fun i _ => ?_
      simp only [mem_image, mem_range, Function.update_self]
      exact exists_congr fun j' => and_congr_right fun h' => by rw [w570199 j' h']

variable (G I) in
theorem w462241 [Nonempty I] : ∃ (m : ℕ) (w : Fin m → G) (A : Fin m → Finset I),
    Fintype.card I ≤ 2 * m ∧ m ≤ Fintype.card I ∧ (∀ j, 2 * #(A j)ᶜ ≤ Fintype.card I) ∧
      ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j' := by
  classical
  have hpos : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨w, hw⟩ := w768550 G I ((Fintype.card I + 1) / 2)
  refine ⟨(Fintype.card I + 1) / 2, fun j => w j,
    fun j => (univ.filter fun i => ∃ j' < (j : ℕ), w j' • i = w j • i)ᶜ,
    by omega, by omega, fun j => ?_, fun j j' i hj hj' h => ?_⟩
  · have := hw j j.2
    have := j.2
    rw [compl_compl]
    omega
  · simp only [mem_compl, mem_filter, mem_univ, true_and, not_exists, not_and] at hj hj'
    rcases lt_trichotomy (j : ℕ) j' with hlt | heq | hlt
    · exact absurd h (hj' j hlt)
    · exact Fin.ext heq
    · exact absurd h.symm (hj j' hlt)

variable (G) in
theorem w214825 [Nonempty I] {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) (R : ℕ) :
    ∃ g : Fin R → G, 2 ^ R * #{i : I | ∀ k, g k • i ∉ A} ≤ Fintype.card I := by
  induction R with
  | zero => exact ⟨fun _ => 1, by simp⟩
  | succ R ih =>
    obtain ⟨g, hg⟩ := ih
    set C : Finset I := {i : I | ∀ k, g k • i ∉ A} with hC
    obtain ⟨a, ha⟩ := w200261 (G := G) fun i : I => if i ∈ C then Aᶜ else ∅
    have hsum : ∑ i : I, #(if i ∈ C then Aᶜ else ∅ : Finset I) = #C * #Aᶜ := by
      simp [apply_ite card, sum_ite_mem]
    have hnew : (univ.filter fun i : I => ∀ k, (Fin.cons a g : Fin (R + 1) → G) k • i ∉ A) =
        univ.filter fun i => a • i ∈ (if i ∈ C then Aᶜ else ∅ : Finset I) := by
      refine filter_congr fun i _ => ?_
      by_cases hi : ∀ k, g k • i ∉ A <;> simp [hC, Fin.forall_fin_succ, hi]
    refine ⟨Fin.cons a g, ?_⟩
    rw [hnew]
    set n := #{i | a • i ∈ (if i ∈ C then Aᶜ else ∅ : Finset I)}
    have w755921 : 2 * n ≤ #C := by
      refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := I))
      rw [hsum] at ha
      nlinarith
    calc 2 ^ (R + 1) * n = 2 ^ R * (2 * n) := by ring
      _ ≤ 2 ^ R * #C := Nat.mul_le_mul_left _ w755921
      _ ≤ _ := hg

variable (G) in
theorem w575774 [Nonempty I] {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) : ∃ (g : Fin R → G) (κ : I → Fin R), ∀ i, g (κ i) • i ∈ A := by
  obtain ⟨g, hg⟩ := w214825 G hA R
  have none : #{i : I | ∀ k, g k • i ∉ A} = 0 := by
    by_contra h
    have := Nat.le_mul_of_pos_right (2 ^ R) (Nat.pos_of_ne_zero h)
    omega
  have all : ∀ i, ∃ k, g k • i ∈ A := by
    intro i
    by_contra h
    exact (card_eq_zero.1 none ▸ notMem_empty i) (mem_filter.2 ⟨mem_univ i, not_exists.1 h⟩)
  choose κ hκ using all
  exact ⟨g, κ, hκ⟩

end w357961.v174784.w647763
