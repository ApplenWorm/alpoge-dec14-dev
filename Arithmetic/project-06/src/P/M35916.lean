import P.M14803
import P.M35633
import P.M90569

namespace w439130.w777336
open w351061 w439130.V w439130.V.w121505

theorem w229485 :
    w637914 (fun n β _ => w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] n β + 1) ^ 5) + L) + d := by
  have frames := v819083.w293031
  unfold v819083.w864398 at frames
  have h := w623228 w401161.w683356 w564485.reg w564485.linear w564485.dependent _ _
    (w632948 w650604.bounded v480369.root frames)
  beta_reduce at h
  exact h

theorem w820305 : w989021 ∧ w822014 ∧ w564861 :=
  w893989 v480369 w652370 (fun n β => w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [w524489]) w229485

theorem w837330 : w989021 := w820305.1

theorem w390179 : w822014 := w820305.2.1

theorem w673032 : w564861 := w820305.2.2

theorem w602599 : w052580.w610358 := w436503 w673032

end w439130.w777336
