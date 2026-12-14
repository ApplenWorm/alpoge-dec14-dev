import P.M58000

section

noncomputable section
namespace w439130.V.w618655.v633830
open w351061 NumberField MvPolynomial Module

def v468098 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), w991101 T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    w991101 (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end w439130.V.w618655.v633830
