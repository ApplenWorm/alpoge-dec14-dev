module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w315707 (g : SL(2, ℤ)) (τ : ℍ) :
    Nat.card {h : SL(2, ℤ) // h • (g • τ) = g • τ} = Nat.card {h : SL(2, ℤ) // h • τ = τ} :=
  Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, by rw [mul_smul, mul_smul, h.2, inv_smul_smul]⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹, by rw [mul_smul, mul_smul, inv_smul_smul, h.2]⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }

end w387988
