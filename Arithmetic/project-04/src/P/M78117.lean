import P.M37789
import P.M21288
set_option autoImplicit false

namespace w740347.w196953

theorem move : w042696 := by
  intro E L σ _ w510753 _ _ _ _ _ ψ Z D₀ n D y w512847 cr hy
  let _ := ψ.toAlgebra
  have := w512847.fin
  have w148793 : IsTranscendenceBasis ℚ Z := w512847.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, w271445, hj⟩ := w101421.w370779 w148793 w512847.dual cr.tb cr.dual hy
  refine ⟨j, w271445, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have w753228 := w101421.w126604 cr.tb u0 ht hw
  obtain ⟨u', w663818, h1, h2, pr⟩ := w101421.v918387 w148793 e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (w474649 E σ u' w510753.fg w663818).1
  refine ⟨w101421.w431777 w753228 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (w101421.v761359 w753228 hk u0 ht hw (fun N K h c hc => ?_) e w663818 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.w050328 (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end w740347.w196953
