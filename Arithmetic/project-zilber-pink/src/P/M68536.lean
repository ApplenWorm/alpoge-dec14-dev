module
public import P.M97562

@[expose] public section

namespace w439130.w611278.v276569

theorem w014738 : w429173 := by
  intro S R _ _ _ hinj _
  have : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).mpr hinj
  refine le_antisymm (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S R))
    fun p q hpq ↦ Ideal.IsIntegral.under_lt_under (R := S) hpq) (iSup_le fun l ↦ ?_)
  obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective S R l.head
  have : P.asIdeal.LiesOver l.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  exact hL ▸ Order.LTSeries.length_le_krullDim L

end w439130.w611278.v276569
