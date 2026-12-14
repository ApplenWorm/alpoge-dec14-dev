import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski

namespace w439130.w733592.w406535

theorem w296823 (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

theorem w632487 (k K L : Type) [Field k] [Field K] [Field L] [CharZero K]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    Function.Injective (KaehlerDifferential.mapBaseChange k K L) := by
  have := w296823 K L
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k K L x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end w439130.w733592.w406535
