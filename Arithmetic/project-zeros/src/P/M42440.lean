module
public import P.M25431
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875.w795434

open w883580 w357961 w357961.w080701 w903466 w920300

theorem w003628 {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q w856897 : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (w856897 α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (w815254 : ∀ α ∈ ch, w856897 α = w484347 Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : w131897 → v476208 N ch q w856897) (hC : w369767 C) :
    w357961.w080701.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have w220495 : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((w856897 k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have w190203 : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have w595136 : ((w856897 k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul w190203 w595136]
    have w587115 : Real.log ((w856897 k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [w815254 _ k.2, w484347, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [w357961.w080701.w369767.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((w856897 k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => w220495 k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end w920300.w636875.w795434
