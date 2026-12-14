module
public import P.M91011

@[expose] public section

namespace w439130.V.w159965

open MvPolynomial

variable (k : ℕ)

def w747048 : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (w747048 k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (w747048 k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (w747048 k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (w747048 k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def w453405 : Module.Basis (Fin k) (w747048 k) Ω[w747048 k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (w747048 k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def w196163 :
    Module.Basis (Fin k) (w747048 k) (Derivation ℚ (w747048 k) (w747048 k)) :=
  (w453405 k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (w747048 k))

theorem w818083 (i j : Fin k) :
    w196163 k j (algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, w196163 k j y = (w453405 k).dualBasis j (KaehlerDifferential.D ℚ (w747048 k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (w747048 k) (algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (X i)) =
      w453405 k i := by
    rw [w453405, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end w439130.V.w159965
