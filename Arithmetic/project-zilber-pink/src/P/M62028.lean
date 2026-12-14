import P.M32929
import P.M47911

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix NormedSpace
variable {n : ℕ} {L : w148367 n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem w065842 : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem w064944 {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem w035104 : exp (-δ) * exp δ = 1 := by
  simpa using w064944 δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem w815470 [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using w064944 δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem w986255 : Continuous fun t : 𝕂 => exp (t • δ) := w065842 𝕂 δ
theorem w755093 : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (w035104 𝕂 δ)
variable {δ} in
theorem w232733 (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : w954675 L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    w815470 (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, w512220]⟩, fun _ _ => by
      simp only [smul_mulVec, w758509, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, w755093, one_mul]
end

theorem w206903 (Z : Fin n → 𝕂) : w954675 L (exp (ad L 𝕂 Z)) := w232733 (w343292 Z)

theorem w421469 {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ v202846 L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ v202846 L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (w986255 _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := w715738 L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← w758509]
    exact (w206903 _).w715738 (w755093 _) (connectedComponentIn_subset _ _ hy))
  rw [v202846, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem w445618 (D : w063846) (Z : w295602 D.n ℝ) : N.v298013 D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (w755093 _), w206903 Z⟩, fun _ => w421469 Z⟩

end w581521.L
