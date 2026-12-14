module
public import P.M28601
public import P.M30053

@[expose] public section

namespace w439130.v262029.w988133.v645707.w049159
open Polynomial

theorem w125492 : w640362 := by
  intro R _ _ W f hW
  refine ⟨w687004.w154392 hW, fun h K _ _ ϑ w370961 => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, w370961, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end w439130.v262029.w988133.v645707.w049159
