import P.M74371

set_option autoImplicit false
noncomputable section
namespace w872523.P.v949032
open w872523 Polynomial
open w810138.w645496 (w870640)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem w147353 (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem v370822 {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [w147353, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : w870640} (hK : ∀ x : K, e x ∈ k) (σ : w409063 k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := v370822 e (by rw [w147353]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := v370822 e (by rw [w147353]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := v370822 e (by simp [w147353])
  map_add' x y := v370822 e (by simp [w147353])
  commutes' c := v370822 e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem w484961 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : w870640} (hK : ∀ x : K, e x ∈ k) (σ : w409063 k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : w870640} (hK : ∀ x : K, e x ∈ k) :
    w409063 k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => v370822 e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, w484961, w484961, w484961]
    exact v370822 e (by rw [w147353, w147353]; rfl)

theorem w175111 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : w870640} (hK : ∀ x : K, e x ∈ k) (σ : w409063 k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := w147353 e _ _

end w872523.P.v949032
