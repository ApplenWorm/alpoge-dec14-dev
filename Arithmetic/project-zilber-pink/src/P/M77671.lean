import P.M31693
import P.M53993

set_option autoImplicit false
namespace w399838.v999912.w105176

theorem w025910 : w057177 := fun a _ _ _ P p hA hD => (v852754 a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end w399838.v999912.w105176
