module
public import P.M71440
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w454266

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v599355

theorem w634051 {w : w178017} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : w889322 w (Box fun _ : σ => Q)} {y : w889322 w (Box fun _ : σ => q)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Le w961946 ξ y (δ * Real.sqrt (Fintype.card σ))) :
    Le w961946 (w255945 r ξ) (w255945 r y) (r * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) := by
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  have h1 := v477383.w361091 fun l : Fin (r + 1) => v477383.w196144 h (((r - (l : ℕ) : ℕ) : ℝ≥0))
  have h2 := v477383.w854150 (v477383.w522502 h1 (w223430 σ r Q))
    (v477383.w546029 (w223430 σ r q))
  refine v477383.w879698 h2 ?_
  have hbound : ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 ≤
      ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
    calc ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2
        ≤ ∑ _l : Fin (r + 1), ((r : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 := by
          gcongr with l
          exact_mod_cast Nat.sub_le r l
      _ = ((r : ℝ) + 1) * ((r : ℝ) ^ 2 * δ ^ 2 * (Fintype.card σ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast
          ring
      _ = ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2)
      ≤ Real.sqrt (((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = (r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1))) := Real.sqrt_sq (by positivity)

end w920300.v599355.w454266
