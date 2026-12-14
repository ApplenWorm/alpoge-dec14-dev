module
public import P.M86779

@[expose] public section

noncomputable section
namespace w387988.w897473

namespace w989958

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def w803423 : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end w989958

theorem w664289 : w989958 := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have w512847 : (w989958.w803423 D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, w989958.w803423]
  have w428092 := (w989958.w803423 D).map_det Z
  have w557112 : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [w512847, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    w557112, htrace] at w428092
  have hsnd := congrArg TrivSqZeroExt.snd w428092
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, w989958.w803423] at hsnd
  exact hsnd

end w387988.w897473
