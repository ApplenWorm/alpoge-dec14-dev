import P.M83913
import P.M61021
import P.M81413
import P.M34668

namespace w439130.w705092.w541206.v476208

theorem w782449 : w117994 := by
  intro w686387 R _ g C hC
  refine ⟨w882896.w761177 hC, fun j hj => w882896.w887295 hC hj,
    fun C' hC' hg hr => w882896.w160304 hC hC' hg hr, w882896.w816360 hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.w121456 ρ hC, BaseChange.w314033 ρ C, BaseChange.w358382 ρ,
      fun y hy => BaseChange.w843667 ρ hy, fun C' μ Φ Φ' _ h w763155 hcomm => BaseChange.v187437 ρ h w763155 hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.w639308 ρ hρ hC (w882896.w761177 hC) hc⟩
  obtain ⟨Φ, hΦ, w734129⟩ := ((w686387 R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, w911673⟩ := w924271.w768716 hC hΦ w734129
  exact ⟨C', Φ, h1, h2, h3, w734129, h4, h5, w911673⟩

end w439130.w705092.w541206.v476208
