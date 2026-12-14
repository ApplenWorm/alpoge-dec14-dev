import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix

namespace w675311.w776185.v511044

theorem v365672 {W A : Type} [AddCommGroup W] [Module ℂ W] [Ring A] [Algebra ℂ A] (e : W →ₗ[ℂ] A) (h : ∀ ξ, e ξ * e ξ = 0)
    {m : ℕ} (ξ : Fin m → W) (C : Matrix (Fin m) (Fin m) ℂ) :
    (List.ofFn fun j => e (∑ k, C j k • ξ k)).prod = C.det • (List.ofFn fun j => e (ξ j)).prod := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W [⋀^Fin m]→ₗ[ℂ] A, ∀ v, Φ v = (List.ofFn fun j => e (v j)).prod :=
    ⟨(ExteriorAlgebra.lift ℂ ⟨e, h⟩).toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ m), fun v => by
      simp [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def]⟩
  rw [← hΦ, ← hΦ, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have u := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin m))
    ((l.compAlternatingMap Φ).compLinearMap (Fintype.linearCombination ℂ ξ))) fun j k => C j k
  rw [AlternatingMap.smul_apply, Pi.basisFun_det_apply] at u
  simp only [AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply, Pi.basisFun_apply,
    Fintype.linearCombination_apply_single, one_smul] at u
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul, mul_comm]
  exact u

theorem v757872 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (m : ℕ) (X : Fin m → E) (η : Fin m → E →L[ℝ] ℂ), (∀ k, η k (X k) = 1) ∧ (∀ ξ : E →L[ℝ] ℂ, ξ = ∑ k, ξ (X k) • η k) ∧
      ∀ (A : E →L[ℝ] E) (ξ : Fin m → E →L[ℝ] ℂ),
        (of fun j k => ξ j (A (X k))).det = (A.det : ℝ) * (of fun j k => ξ j (X k)).det := by
  let b := Module.finBasis ℝ E
  have ex : ∀ (ξ : E →L[ℝ] ℂ) y, ξ y = ∑ k, ξ (b k) * (b.repr y k : ℝ) := fun ξ y => by
    conv_lhs => rw [← b.sum_repr y, map_sum]
    simp only [map_smul, Complex.real_smul, mul_comm]
  refine ⟨_, b, fun k => Complex.ofRealCLM ∘L LinearMap.toContinuousLinearMap (b.coord k), fun k => by simp,
    fun ξ => ContinuousLinearMap.ext fun y => (ex ξ y).trans (by simp), fun A ξ => ?_⟩
  rw [mul_comm, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, ← Complex.ofRealHom_eq_coe, RingHom.map_det, ← det_mul]
  congr 1
  ext j k
  rw [of_apply, ex]
  simp [mul_apply, LinearMap.toMatrix_apply]

open scoped ContDiff in
theorem v275329 {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (f : D → V →L[ℂ] V) (h : ∀ u, ContDiff ℝ ∞ fun x => f x u) : ContDiff ℝ ∞ f := by
  let b := Module.finBasis ℂ V
  have e : f = fun x => ∑ k, ContinuousLinearMap.smulRightL ℂ V V (LinearMap.toContinuousLinearMap (b.coord k)) (f x (b k)) := by
    ext x u
    conv_lhs => rw [← b.sum_repr u, map_sum]
    simp
  rw [e]
  exact ContDiff.sum fun k _ => ((ContinuousLinearMap.contDiff _).restrict_scalars ℝ).comp (h _)

open scoped ContDiff in
theorem v791119 {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : (E →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V) (ξ : E →L[ℝ] ℂ) (f : (E →L[ℝ] E) → V) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun A => e (ξ ∘L A) (f A) :=
  (e.isBoundedBilinearMap.contDiff.restrict_scalars ℝ).comp ((contDiff_const.clm_comp contDiff_id).prodMk h)

end w675311.w776185.v511044
