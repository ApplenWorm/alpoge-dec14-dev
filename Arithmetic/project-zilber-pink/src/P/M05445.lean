import P.M90515
import P.M78788
import P.M02356

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open w810138 Matrix MvPolynomial w056784 w056784.v542856
open w299695 (w524132 E w731930 Le w579519 w689939 w848451 w633640 w718892 w938564)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem v785543 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w959335 : w588623) (go : w638137) (al : w824166 6) (mu' : w676879 6)
    (z : w133879) : w217556 ∧ w366806 :=
  have sp : w701412 := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨w111303 G l k b w959335 go sp z, w079754 G l k b w959335 go sp mu' z⟩
end w228282.v542856
