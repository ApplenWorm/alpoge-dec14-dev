import Mathlib

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185.w759631

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℕ}

theorem v463997 {g : Fin a → E → F} {G : E → F} {z : E} (r : ℝ) (h : G =ᶠ[𝓝 z] fun y => r • ∑ i, g i y)
    (hg : ∀ i, ContDiffAt ℝ ∞ (g i) z) : ContDiffAt ℝ ∞ G z ∧ fderiv ℝ G z = r • ∑ i, fderiv ℝ (g i) z := by
  refine ⟨((ContDiffAt.sum fun i _ => hg i).const_smul r).congr_of_eventuallyEq h, ?_⟩
  rw [h.fderiv_eq]
  exact ((HasFDerivAt.fun_sum fun i _ => ((hg i).differentiableAt (by simp)).hasFDerivAt).fun_const_smul r).fderiv

theorem v892529 {Y M : Type} [AddCommMonoid M] {e : Fin a → Y} {t : Set Y} (h : Set.BijOn e Set.univ t) (w : Y → M) :
    ∑ᶠ y ∈ t, w y = ∑ i, w (e i) := by
  rw [← finsum_mem_eq_of_bijOn (f := fun i => w (e i)) e h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem w885214 (ha : 0 < a) (J X : E →L[ℝ] E) (D : Fin a → E →L[ℝ] E)
    (h : ∀ i, (1 / 2 : ℝ) • (X + J ∘L X ∘L J) = (1 / 2 : ℝ) • (D i + J ∘L D i ∘L J)) :
    (1 / 2 : ℝ) • (X + J ∘L X ∘L J) =
      (1 / 2 : ℝ) • (((a : ℝ)⁻¹ • ∑ i, D i) + J ∘L ((a : ℝ)⁻¹ • ∑ i, D i) ∘L J) := by
  obtain ⟨A, hA⟩ : ∃ A : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E), ∀ X, (1 / 2 : ℝ) • (X + J ∘L X ∘L J) = A X := by
    refine ⟨⟨⟨fun X => (1 / 2 : ℝ) • (X + J ∘L X ∘L J), fun X Y => ?_⟩, fun r X => ?_⟩, fun _ => rfl⟩
    · simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      module
    · simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, RingHom.id_apply]
      module
  simp only [hA] at h ⊢
  have a0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  rw [map_smul, map_sum, Finset.sum_congr rfl fun i _ => (h i).symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ a0]

theorem w743625 {n : ℕ} (r : ℝ) (D : Fin a → E →L[ℝ] ℂ) (u v : E) (W : Fin a → Fin n → ℂ) (g : Fin n → ℂ)
    (h : ∀ i, (1 / 2 : ℂ) • (D i u + I • D i v) = ∑ j, W i j * g j) :
    (1 / 2 : ℂ) • ((r • ∑ i, D i) u + I • (r • ∑ i, D i) v) = ∑ j, (r • ∑ i, W i) j * g j := by
  have e1 : ∑ j, (r • ∑ i, W i) j * g j = r * ∑ i, ∑ j, W i j * g j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Finset.sum_apply, Complex.real_smul, mul_assoc, Finset.sum_mul]
  have e2 : ∀ x, (r • ∑ i, D i) x = r * ∑ i, D i x := fun x => by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, Complex.real_smul]
  rw [e1, e2, e2, ← Finset.sum_congr rfl fun i _ => h i, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp only [smul_eq_mul]
  ring

end w675311.w776185.w759631
