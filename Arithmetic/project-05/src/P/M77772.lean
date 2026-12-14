module
public import P.M36490
public import P.M88261

@[expose] public section

noncomputable section
namespace w387988.w430892.w775300
open MvPolynomial w316152

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : w725540 law V}

theorem w927112 {α β : V → V} {D : ℕ} (hα : w550705 c α D)
    (hβ : w550705 c β D) : w550705 c (fun v => α v - β v) ((w874027 law + 2) * D) := by
  simpa using hα.v121055 hβ

theorem w115552 {P : V → V} {d : ℕ} (hP : w550705 c P d) :
    w550705 c (fun _ => 0) ((w874027 law + 2) * d) := by
  simpa using w927112 hP hP

theorem w980952 {P : V → V} {d : ℕ} (hP : w550705 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → w550705 c (fun v => m • P v) ((w874027 law + 2) ^ (4 * t + 1) * d) := by
  set E := w874027 law + 2
  have w400209 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using w115552 hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have w143579 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have w129952 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right w400209 (show 1 ≤ 4 * t + 1 by omega))
    have w120795 : A ≤ E * A := Nat.le_mul_of_pos_left A w400209
    have w462571 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have w512847 := (w115552 hP).mono w129952
    have hneg : w550705 c (fun v => -(k • P v)) (E * A) := by simpa using w927112 w512847 hK
    have heven : w550705 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := w927112 (hK.mono w120795) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have w777271 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w400209 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [w462571]; exact heven.mono w777271
    · have w090764 : w550705 c (fun v => -P v) (E * A) := by
        simpa using w927112 w512847 (hP.mono w143579)
      have h := w927112 heven (w090764.mono (Nat.le_mul_of_pos_left _ w400209))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, w462571]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w400209 (by norm_num))

theorem w032941 {m : ℕ} (hm : m ≠ 0) :
    w550705 c (fun v : V => m • v) ((w874027 law + 2) ^ 5 * m ^ (4 * (w874027 law + 2))) := by
  set E := w874027 law + 2
  have h := w980952 (w664699 c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have w463900 : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ w463900

theorem w338106 {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, w082701, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t w082701
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem w515607 (c : w725540 law V) (w795580 : w603568) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (w874027 law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := w558616 c w795580 (W : Set V)
  set E := w874027 law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => w338106 fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : w550705 c α (E ^ 5 * m ^ (4 * E)) := w032941 hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have w102701 : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro w573381
      obtain ⟨w', hw', hmw⟩ := hW m hm v w573381
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [w102701]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end w387988.w430892.w775300
