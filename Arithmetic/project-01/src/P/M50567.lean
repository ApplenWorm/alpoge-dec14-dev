import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.v035323
open Matrix
open w810138 (w654877)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem w856003 (R : Type) [Ring R] : v930430 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem w591481 (R : Type) [Ring R] (a : Matrix ι ι ℤ) : v930430 R aᵀ = (v930430 R a)ᵀ := by
  ext; simp

theorem v193183 (R : Type) [Ring R] (γ : GL ι ℤ) : v930430 R γ.1 * v930430 R γ⁻¹.1 = 1 := by
  rw [← w099627, Units.mul_inv, w856003]

theorem w324086 (R : Type) [Ring R] (γ : GL ι ℤ) : v930430 R γ⁻¹.1 * v930430 R γ.1 = 1 := by
  rw [← w099627, Units.inv_mul, w856003]

theorem w752579 (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : v930430 R γ.1 * (v930430 R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, v193183, Matrix.one_mul]

theorem w959032 (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (v930430 R γ⁻¹.1)ᵀ * ((v930430 R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, v193183, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (v930430 ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (v930430 ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, w324086, one_mulVec] using this

def w794360 (L : w911996 Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι w603599 where
  toFun s := v930430 w603599 γ⁻¹.1 * L.ρ s * v930430 w603599 γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact w324086 w603599 γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, w752579]

end w872523.P.v035323

open Matrix w872523.P.v035323 in
theorem w872523.P.v040221 (w270717 : w872523.w411545) : w872523.w883958 := by
  intro Γ ι _ _ _ L χ w920755
  obtain ⟨E, hj, ⟨w553300, hpd⟩, hinv⟩ := w920755
  obtain ⟨γ, w, hw⟩ := w270717 ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1)ᵀ * w872523.v930430 ℝ (γ.1ᵀ * E * γ.1) =
      (w872523.v930430 ℝ γ.1)ᵀ * (L.jᵀ * w872523.v930430 ℝ E) * w872523.v930430 ℝ γ.1 := by
    rw [w872523.w099627, w872523.w099627, w591481]
    simp only [transpose_mul, Matrix.mul_assoc, w959032]
  refine ⟨γ, ⟨w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1, w794360 L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show w872523.v930430 ℝ γ.1 * (w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1) = L.j * w872523.v930430 ℝ γ.1
    simp only [Matrix.mul_assoc, w752579]
  · show w872523.v930430 w872523.w603599 γ.1 * (w872523.v930430 w872523.w603599 γ⁻¹.1 * L.ρ s * w872523.v930430 w872523.w603599 γ.1) = L.ρ s * w872523.v930430 w872523.w603599 γ.1
    simp only [Matrix.mul_assoc, w752579]
  · show w872523.v930430 ℝ γ⁻¹.1 * L.j = w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1 * w872523.v930430 ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, v193183, Matrix.mul_one]
  · show w872523.v930430 w872523.w603599 γ⁻¹.1 * L.ρ s = w872523.v930430 w872523.w603599 γ⁻¹.1 * L.ρ s * w872523.v930430 w872523.w603599 γ.1 * w872523.v930430 w872523.w603599 γ⁻¹.1
    simp only [Matrix.mul_assoc, v193183, Matrix.mul_one]
  · show w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1 * (w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, w752579]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, w324086]
  · simp only [transpose_mul, transpose_transpose, w553300, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1)ᵀ * w872523.v930430 ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (w872523.v930430 w872523.w603599 γ⁻¹.1 * L.ρ s * w872523.v930430 w872523.w603599 γ.1)ᵀ * w872523.v930430 w872523.w603599 (γ.1ᵀ * E * γ.1) *
        (w872523.v930430 w872523.w603599 γ⁻¹.1 * L.ρ s * w872523.v930430 w872523.w603599 γ.1) = χ s • w872523.v930430 w872523.w603599 (γ.1ᵀ * E * γ.1)
    rw [w872523.w099627, w872523.w099627, w591481]
    simp only [transpose_mul, Matrix.mul_assoc, w959032, w752579]
    rw [show (L.ρ s)ᵀ * (w872523.v930430 w872523.w603599 E * (L.ρ s * w872523.v930430 w872523.w603599 γ.1)) =
      ((L.ρ s)ᵀ * w872523.v930430 w872523.w603599 E * L.ρ s) * w872523.v930430 w872523.w603599 γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show w810138.w654877 _ ((w872523.v930430 ℝ γ⁻¹.1 * L.j * w872523.v930430 ℝ γ.1)ᵀ * w872523.v930430 ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
