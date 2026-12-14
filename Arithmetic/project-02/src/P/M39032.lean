import P.M85002
import P.M42007
import P.M53060
import P.M73606
import P.M59744

namespace w439130.w906888.v285448

theorem w607789 : w600693 := w016329 w591097.w623884 w591097.w678856 w591097.w652432
  fun d n M p _ hp => w949381.w700799 d n M p hp _

open w357961.w560388.w846893 in
theorem w967168 : w293600 fun d n M => min (w846084.w892680 d n M) (w949381.w424983 d n M) := by
  refine w016329 w591097.w623884 w591097.w678856 w591097.w652432 fun d n M p _ => ?_
  rcases le_total (w846084.w892680 d n M) (w949381.w424983 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => w846084.w829689 d n M p hp _ θ Q hθ
      (w606670.2 fun a ha => (w606670.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => w949381.w700799 d n M p hp _

end w439130.w906888.v285448
