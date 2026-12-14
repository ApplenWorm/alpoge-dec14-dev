module

public import P.M76324

@[expose] public section

open Finset Real
noncomputable section
namespace w357961.v816579.v601317
open v174784 v174784.w826420

private theorem w386434 (f : v297605 →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * w295566 θ p := by
  set z : ℂ := ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (EuclideanSpace.single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (EuclideanSpace.single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, w295566, ← h0, ← h1]
  ring

theorem w995838 {K : Set v297605} (hK : K.Finite) {p : v297605}
    (h : ∀ θ, ∃ q ∈ K, w295566 θ p ≤ w295566 θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := w386434 f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem w645272 (n : ℕ) (e : ℕ → v297605) :
    Continuous fun θ => ∑ i ∈ range n, |w295566 θ (e i)| :=
  continuous_finsetSum _ fun i _ => (w214060 (e i)).abs

theorem w511424 (n : ℕ) (e : ℕ → v297605) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |w295566 θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (w214060 (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => w932294 (e i) 0

theorem w638469 {K : Set v297605} (hK : Bornology.IsBounded K) :
    Continuous fun θ => v928440 K θ + v928440 K (θ + π) :=
  (w107125 hK).add ((w107125 hK).comp (continuous_id.add continuous_const))

theorem w299327 {K : Set v297605} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → v297605} (h : ∀ φ, ∑ i ∈ range n, |w295566 φ (e i)| ≤ 2 * (v928440 K φ + v928440 K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * w772680 K := by
  have hi := w816378 (by positivity : (0 : ℝ) ≤ 0 + π) (w645272 n e)
    (continuous_const.mul (w638469 hK)) fun φ _ => h φ
  simp only [Pi.mul_apply] at hi
  rw [w511424, intervalIntegral.integral_const_mul, ← w767799 hK] at hi
  linarith

theorem w419640 {K : Set v297605} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → v297605} {δ : ℝ}
    (h : ∀ φ, 2 * (v928440 K φ + v928440 K (φ + π)) ≤ ∑ i ∈ range n, |w295566 φ (e i)| + δ) :
    2 * w772680 K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := w816378 (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (w638469 hK))
    ((w645272 n e).add continuous_const) fun φ _ => h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← w767799 hK, intervalIntegral.integral_add
    ((w645272 n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    w511424, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

end w357961.v816579.v601317
