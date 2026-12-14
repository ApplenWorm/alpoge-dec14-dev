import P.M76206
import P.M89270
import P.M97688
import P.M27617
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872 v699051 w748115 w039537 v200799 Int)
open w964983 (w731612 v930430 w135607)
open w964983.P (w350410)
open N (v298013 w165337)
open Z.w384949 (w818455 w731153 w104969)
variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : v699051 H) (s : v699051 D) (b : w748115 H D φ N X)
include s' s b
omit s' s b
variable (cn : w731612) (k : w738794) (w857745 : w260610) (red : w883958) (w665339 : F.w194522) (w092225 : w964983.w388141) (bp : w964983.w412839) (sl : w964983.w067304) (w541791 : w964983.w383603)
  (fg : w541723) (w518440 : w540033)
include cn k w857745 red w665339 w092225 bp sl w541791 fg w518440
theorem w164172 : w318649 := fun n => (w518440 n).v817128 fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, w087246, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, w630743, w367541, w030712, w437510⟩ := w765008 cn k w857745 red w665339 w092225 bp sl w541791 fg w518440 D H φ N N s s' b
  exact ⟨q, j, q0, w087246, w367541, w630743, fun M w f F => w030712 _ _ w f (dvd_mul_right 3 M) (t M) (w632733.K.w414554 F (dvd_mul_left _ _)), w437510⟩
end w581521.w569026.w544176
