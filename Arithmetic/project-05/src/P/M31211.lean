module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry

attribute [-instance] w596018.v398430

theorem w424881 : w022467 := by
  intro hz b
  obtain ⟨h, hpre, w062432, w732136⟩ := hz b
  refine ⟨h, ?_, w732136⟩
  rw [w380778, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans w062432.radical

end w439130.V.w052580
