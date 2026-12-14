module
public import P.M75620

@[expose] public section

noncomputable section
namespace w387988.w607049

instance w679785 {σ R : Type} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

abbrev w975090 (F : Type) [Field F] (d : ℕ) : Type :=
  FractionRing (MvPowerSeries (Fin d) (AlgebraicClosure F))

abbrev w753350 {ι T F : Type} [Field F] {r d : ℕ}
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w : ι → MvPowerSeries T F) (w972207 : Fin (r + 1) → ι) :
    IntermediateField (AlgebraicClosure F) (w975090 F d) :=
  IntermediateField.adjoin (AlgebraicClosure F)
    (Set.range fun l =>
      algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (w975090 F d) (Φ (w (w972207 l))))

end w387988.w607049
