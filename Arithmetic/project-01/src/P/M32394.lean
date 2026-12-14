import Mathlib
set_option autoImplicit false

open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace

namespace w675311.w776185.w171972
theorem w857745 {r : ℕ} (Y : Matrix (Fin r) (Fin r) ℂ) (u v : Fin r → ℂ) :
    ⟪(WithLp.toLp 2 (Y *ᵥ u) : EuclideanSpace ℂ (Fin r)), WithLp.toLp 2 v⟫_ℂ = ∑ i, star (u i) * (Yᴴ *ᵥ v) i := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec, ← dotProduct_mulVec]
  rfl
theorem w513605 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {r : ℕ} {Φ : ℂ → B} {t₀ : ℂ} (w464246 : AnalyticAt ℂ Φ t₀) {f : B → Fin r → ℂ}
    (h : ∀ᶠ t in 𝓝 (Φ t₀), DifferentiableAt ℂ f t) (u : Fin r → ℂ) : AnalyticAt ℂ (fun t => ∑ i, u i * f (Φ t) i) t₀ :=
  have := FiniteDimensional.complete ℂ B
  Complex.analyticAt_iff_eventually_differentiableAt.2 (((w464246.continuousAt.eventually h).and w464246.eventually_analyticAt).mono fun t a =>
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_pi.1 (a.1.comp t a.2.differentiableAt) i).const_mul _)
theorem w825663 {r p : ℕ} {T : Matrix (Fin r) (Fin r) ℂ} {x : Fin p → Fin r → ℂ} (h : ∀ a, T *ᵥ x a = 0) {y : EuclideanSpace ℂ (Fin r)}
    (m : y ∈ Submodule.span ℂ (Set.range fun a => (WithLp.toLp 2 (x a) : EuclideanSpace ℂ (Fin r)))) : T *ᵥ y.ofLp = 0 :=
  (Submodule.span_le (p := LinearMap.ker (T.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).toLinearMap))).2 (Set.range_subset_iff.2 h) m
theorem v952775 {p : ℕ} {D G C K σ τ : ℝ} {w : Fin p → ℝ} (w400965 : 0 ≤ G) (C0 : 0 ≤ C) (w118748 : 0 ≤ σ) (l : σ ≤ K * τ) (h : D ≤ G * ∏ a, w a ^ 2) (b : ∀ a, w a ^ 2 ≤ 1 + C * σ ^ 3) :
    D * Real.exp (0 * τ ^ 2 - p * (C * K ^ 3) * τ ^ 3) ≤ G := by
  have : ∏ a, w a ^ 2 ≤ ∏ _a : Fin p, Real.exp (C * K ^ 3 * τ ^ 3) := by
    gcongr with a
    refine (b a).trans (le_trans ?_ (Real.add_one_le_exp _))
    rw [mul_assoc, ← mul_pow, add_comm]
    gcongr
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at this
  rw [zero_mul, zero_sub, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left this w400965)
end w675311.w776185.w171972
