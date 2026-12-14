module
public import P.M07945
public import P.M01645
public import P.M17798
public import P.M47574
public import P.M55048

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

section w775258

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w502178 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : w786356 (0 : R) Z = Z := by
  have h1 : w846005 r (0 : R) = 1 := by
    ext i l
    simp only [w846005, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [w786356, h1]

theorem w262185 (S : w911996 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → w228079 r)
    (hb : ∀ φ i, w849085 n (b φ i)) {E : w131897 → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) :
    (w381257 Finset.univ fun φ => Cone.v896483 S n (b φ) fun o l => E o (φ, l)) =
      Cone.v896483 S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), w255659 S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (w883580.Cone.w616143 S (hb q.1 q.2))
  rw [Cone.v896483, w900957.w010747 hu]
  rfl

end w775258

theorem w422544 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → w228079 m) (ha : ∀ φ, w192414 n (a φ)) (hb : ∀ φ, w192414 n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : w131897 → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    dist (c • v173046.w720366 (w := w) P n a E (some 0)) (v173046.w720366 (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [v173046.w720366, dif_neg h7, w903466.v171606, dist_self]
    exact Real.sqrt_nonneg _
  simp only [v173046.w720366, dif_pos h7, w497057, w085783, Int.cast_zero, w502178]
  rw [w262185 _ a (fun φ => ha φ) hE, w262185 _ b (fun φ => hb φ) hE,
    ← Cone.w273869 _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), w849085 n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => w467794.w540474 (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.w908778 _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.w569116.w995299 (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [w812913.w955577] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end w920300.v468098.w210008
