import P.M71183
import P.M95360
set_option autoImplicit false
namespace w803620.w657534

theorem w790521 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (eta : w803620.w584885) (w420516 : w803620.w494866) (w401430 : w803620.w357598) (fin : w803620.w383877) : w803620.w992987 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine v044035 ?_ fin w401430 ge fr f f' w676138 w102785 w824676 eta w420516
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => w013702.v042171 r.1 r.2 t, fun _ _ d d' => w013702.v387518 j t d.dual d'.dual⟩
end w803620.w657534
