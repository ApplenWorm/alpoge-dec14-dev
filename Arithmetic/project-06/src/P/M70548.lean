import P.M44363
import P.M44652
import P.M85888
import P.M24403
import P.M28530

namespace w439130.E
open v896959

def w858269 : ℕ → ℕ := w963279 w497490.w780137 w933082
def w160042 : ℕ → ℕ → ℕ := w543805 w858269 w949398 F.w288696 v692232.v356608 v692232.w053105 v692232.w807173
def v436134 : ℕ → ℕ := w806691 w160042

def w957469 : Prop := w616844 v692232.v356608 v692232.w053105 v692232.w807173

section
variable (hD : w344408 w497490.w780137) (hP : w537860 w933082) (h₁ : w248621) (h₂ : w301703) (h₃ : w735106) (hO : w872128 w949398)
  (hF : w797187 F.w288696) (hA : w292731) (hc : w957469)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem w566191 (d n : ℕ) : w351061.w588642 d (1 / (n + 1)) (w160042 d n) :=
  w340432 (w266231 hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem w916098 (hN : w590723) (n : ℕ) : w351061.w481361 (1 / (n + 1)) (v436134 n) :=
  hN n _ (w566191 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem w774558 (w930378 : Computable w497490.w780137) (w010438 : w310834) (w752463 : Computable w949398) (cF : Computable₂ F.w288696)
    (cm : Computable v692232.w053105) (w292559 : Computable v692232.w807173) (hN : w590723) : w351061.w593162 ∧ w351061.w553820 :=
  have w929975 : Computable₂ w160042 := w779665 _ (w010438.2 _ _ w930378 w010438.1) w752463 cF cm w292559
  ⟨⟨w160042, w929975, w566191 hD hP h₁ h₂ h₃ hO hF hA hc⟩, v436134, w124287 w929975, w916098 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end w439130.E
