import P.M22124
import P.M47524
import P.M11722
import P.M84162

namespace w595962

open w807688

theorem w807485.w563291 {K : w870640} {x : w965667} {A B : w589644 K} (h : w807485 x A) (k : w807485 x B) :
    w926949 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact w297701 c c' (fun y => (h y).trans (k y).symm) z z'

theorem w152422 : w979083 := w029192 w489642

theorem w065804 : w910376 := w446617 w152422

theorem w094272 [Primcodable w340002] (field : w196296) (h : w439130.w611278.w566884) (b : ℕ) :
    w162278 fun _ => b := w183975 field w152422 (.inr h) b

end w595962
