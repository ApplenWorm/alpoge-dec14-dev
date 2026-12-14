module
public import P.M57805

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

private lemma v992507 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma w209679 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def w499484 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem w077092 : w697323 := by
  intro g τ _ U hU α β
  set w938794 := U.map (Int.cast : ℤ → ℝ) with w417225
  set w232442 := U.map (Int.cast : ℤ → ℂ) with w899486
  have w911481 : w938794.map (Complex.ofReal : ℝ → ℂ) = w232442 := by
    simp [w417225, w899486, Matrix.map_map, Function.comp_def]
  have w557112 : IsUnit w938794.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : w938794 *ᵥ (w938794⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv w938794 w557112, one_mulVec]
  unfold w912210
  conv_rhs => rw [← (w499484 U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((w499484 U hU) n) j : ℤ) : ℂ) +
      (((w938794ᵀ *ᵥ α) j : ℝ) : ℂ)) = w232442ᵀ *ᵥ u := by
    have h1 := v992507 Uᵀ n
    have h2 := w209679 w938794ᵀ α
    rw [transpose_map] at h1 h2
    rw [← w899486] at h1
    rw [w911481] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((w938794ᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have w745081 : w232442 *ᵥ (fun j => (((w938794⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := w209679 w938794 (w938794⁻¹ *ᵥ β)
    rw [w911481, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (w232442 * τ * w232442ᵀ) *ᵥ u = (w232442ᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (w232442ᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (w232442ᵀ *ᵥ u) ⬝ᵥ (fun j => (((w938794⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, w745081]
  rw [hshift, hq, hl]

end w439130.w611278
