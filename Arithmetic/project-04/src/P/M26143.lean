module
public import P.M53231

@[expose] public section

namespace w387988

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem w056852 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
        ZMod.stdAddChar (w624301 X Y) * ZMod.stdAddChar (w624301 Y Z) * f Z = f (-X) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key : ∀ Y Z, ZMod.stdAddChar (w624301 X Y) * ZMod.stdAddChar (w624301 Y Z) * f Z =
      ZMod.stdAddChar (w624301 Y (X + Z)) * f Z := by
    intro Y Z
    rw [w254509, AddChar.map_add_eq_mul, w378046 X Y]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, w645160, ite_mul, zero_mul, add_eq_zero_iff_neg_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ (pow_ne_zero 4 hp) _

end w387988
