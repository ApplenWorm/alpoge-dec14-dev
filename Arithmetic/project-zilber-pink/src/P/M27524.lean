import P.M91484
import P.M89270
import P.M30300
import P.M97688
import P.M10027
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset w581521.L
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w748115 w213904)
open w926680 (w277309 w300119 w704127 w651324 w871141 w373212 w697109 w055914)
open w926680.A w569026 w569026.w708367
open w569026.v747052 hiding M
set_option maxHeartbeats 1000000 in
theorem w386944 (pos : w184742) (ld : w678076) : w124727 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ w221971 hc U n => .up (.w095575 (j := 23) (w526158 pos (w678076.w570199 ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ w221971 hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, w886459, w407511, _, w550863, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, w780697, w991243⟩, w669737⟩ => w955484 w399838.B.w398112.Q.v957874 pos (w678076.w570199 ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b w669737 w886459
    (w399838.w930260.w226393.v276258 s1).1 (fun k => w399838.w930260.w448644.1 (w407511 k)) (w399838.w930260.w448644.1 w550863) (w399838.w930260.w448644.1 p1) (w399838.w930260.w448644.1 p2) d σ₀ cut σ₁ w221971 hc
    ⟨U, w399838.w930260.w448644.1 u1, Ψ, fun i j => w399838.w930260.w226393.w172116 (w780697 i j) l, w991243⟩)
end w581521.w011635
