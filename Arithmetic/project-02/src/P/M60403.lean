import P.M87253
import P.M84818
import P.M48703

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem w111741 (Q : MvPolynomial (Fin 1) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + w772194.w142498 ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 : ‖ξ 0‖ ≤ 1 + w772194.w142498 ξ := by
    rw [w772194.w142498, Fin.sum_univ_one]
    nlinarith [sq_nonneg (‖ξ 0‖ - 1)]
  have h1 : 1 ≤ 1 + w772194.w142498 ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_mul, Fin.prod_univ_one, norm_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h0 _).trans ?_) (norm_nonneg _)
  exact pow_le_pow_right₀ h1 ((MvPolynomial.monomial_le_degreeOf 0 hm).trans (MvPolynomial.degreeOf_le_totalDegree Q 0))

theorem w449565.w499379 (H : w449565 φ f b u x) (Δ : MvPolynomial (Fin 1) ℂ) (y : B) :
    (w349048 u Δ).w750543 fun z => x z y := by
  intro O σ hσ
  obtain ⟨N, hN, hP⟩ := H.w625975
  obtain ⟨P, hP⟩ := hP y
  have hc : ∀ ξ ∈ O, σ ξ ∈ u.w482450 univ := fun ξ hξ => (hσ.2.2 ξ hξ).1
  have h1 : ∀ ξ ∈ O, (σ ξ).1 = ξ 0 := fun ξ hξ => congrFun (hσ.2.2 ξ hξ).2 0
  have hp : ∀ q : ℂ[X], DifferentiableOn ℂ (fun ξ : w772194.v506607 1 => q.eval (ξ 0)) O := fun q =>
    (q.differentiable.comp (differentiable_apply 0)).differentiableOn
  have hN' : ∀ ξ ∈ O, N.eval (ξ 0) ≠ 0 := fun ξ hξ => h1 ξ hξ ▸ hN _ (hc ξ hξ).2.1
  refine ((DifferentiableOn.fun_sum (u := Finset.univ) fun (i : Fin k) _ =>
    (hp (P i)).mul ((w800778 u Δ O σ hσ).pow (i : ℕ))).mul ((hp N).inv hN')).congr fun ξ hξ => ?_
  have := hP _ (hc ξ hξ)
  rw [h1 ξ hξ] at this
  exact (eq_mul_inv_iff_mul_eq₀ (hN' ξ hξ)).2 ((mul_comm _ _).trans this)

theorem w449565.v905599 (H : w449565 φ f b u x) (Δ : MvPolynomial (Fin 1) ℂ) (y : B) :
    v024771 u Δ fun z => x z y := by
  obtain ⟨C, N, hC, hy⟩ := H.basis.w127987 y
  obtain ⟨C', hC', hΔ⟩ := w111741 Δ
  have hz : ∀ z ∈ u.w482450 univ, ‖x z y‖ ≤ C * (1 + ‖z.1‖ ^ 2) ^ N := fun z hz => (H.point z hz).1 ▸ hy (x z)
  refine ⟨⟨H.w499379 Δ y, N, C' ^ N * C, fun z hz' => ?_⟩, fun β => ⟨1, one_pos, C * (1 + (‖β‖ + 1) ^ 2) ^ N, ?_⟩⟩
  · have h1 := hΔ fun _ => z.1
    have h2 := hz z hz'
    change ‖MvPolynomial.eval (fun _ => z.1) Δ‖ ^ N * ‖x z y‖ ≤
      C' ^ N * C * (1 + w772194.w142498 fun _ : Fin 1 => z.1) ^ (N * (Δ.totalDegree + 1))
    rw [w772194.w142498, Fin.sum_univ_one] at h1 ⊢
    calc _ ≤ (C' * (1 + ‖z.1‖ ^ 2) ^ Δ.totalDegree) ^ N * (C * (1 + ‖z.1‖ ^ 2) ^ N) := by gcongr
      _ = _ := by ring
  · intro z hz'
    have h1 : ‖z.1‖ ≤ ‖β‖ + 1 := norm_le_of_mem_closedBall (ball_subset_closedBall hz'.1)
    refine (hz z ⟨trivial, hz'.2⟩).trans ?_
    gcongr

end w439130.w705092.w742786
