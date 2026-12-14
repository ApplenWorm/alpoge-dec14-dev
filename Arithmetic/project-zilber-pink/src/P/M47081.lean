import P.M17472
import P.M90916

set_option autoImplicit false
namespace w399838.w424436
open w399838.w060607
variable {F G : Sc}
theorem v957874 (h : ∀ R, A 9 R ≤ F R) : w013658 F := fun _ _ _ _ _ _ _ => v436134.w263977 h
theorem w520274 (h : w961495 F G) : w121271 G := fun R σ _ _ b c => ⟨fun _ _ p u s => w734571.mono ((w894628 (by omega) R).trans (h.w595379 R)) (v436134.w967781 b c p u s),
  fun _ _ _ m x0 e => w758391 (v436134.w648953 b c m x0 e) ((w399838.K.w349825 h.1 (by omega) R).trans (h.v858917 R 5))⟩
end w399838.w424436
