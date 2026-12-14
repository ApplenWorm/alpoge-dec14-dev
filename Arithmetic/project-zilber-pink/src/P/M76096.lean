import P.M57920
import P.M89270
import P.M62553
import P.M34438
import P.M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
theorem w604089 (w309379 : w399838.W.w006174.w132959) (hTR : w975152) (w205450 : w738794) (hFI : w584338) (w393929 : w278384) (hBC : w747308) (hHK : w411986) : w960210 := fun D₀ y₀ t₀ c n => .up (.w095575 (j := 892)
  ((w703980 hTR w205450 hFI w393929 hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨w399838.A 892 R, le_refl (w399838.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f w450000 hf i =>
    w399838.W.w006174.w341556 w309379 (w399838.w930260.w428210.1 s.1.1.1) s.2.1 hBC hHK c (w399838.w930260.w822039.1 s.1.2.1) (fun i => w399838.w930260.w448644.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f w450000 hf⟩⟩)
end w581521.w569026
