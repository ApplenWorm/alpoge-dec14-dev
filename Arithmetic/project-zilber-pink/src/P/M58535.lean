import P.M62355
import P.M86607
import P.M12200
import P.M86302
import P.M21130
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix Polynomial
open L (w954675)
open w692049 (v080436 w277309 w962158)
open w851932 (w022064 w937951)
variable {p n : ℕ} {δ : w427199 n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w624511 : w810138.w831177) (w407511 : w810138.w672972) (grp : w843167) (red : w450873) (rat : w982080) (w644784 : w460388) (w546767 : w419137) (w857745 : w156485)
include w293067 w079641 w624511 w407511 grp red rat w644784 w546767 w857745
theorem w986372 (cn : w399838.w958190.w008321) (w557745 : w399838.w958190.w301010) (w763651 : w937554) : w827067 :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, w488368⟩ := red D C g s
  obtain ⟨w915672, -, w617307⟩ := rat D C g s
  obtain ⟨w905775, -, w546767⟩ := w546767 D C g s
  obtain ⟨w383179, -, fin⟩ := w111903 grp red rat w644784 D C g s
  obtain ⟨w550517, w939991, w857745⟩ := w857745 D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + w915672 + w905775 + w383179 + 3 < p) => cn D C p e (by omega) c1 c2 w915672 w905775 w383179 (grp' p e eg (by omega))
    (w488368 p e eg (by omega)) (w617307 p e eg (by omega)) (w546767 p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + w915672 + 2 * w905775 + w383179 + w550517 + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379 w747348 w583709 =>
    w557745 D C p e (by omega) _ c1 c2 w550517 (w763651 D _ s g.w641148).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (w488368 p e eg (by omega)) w939991
      (w857745 p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379 w747348 w583709 _ (by omega)⟩
theorem w616073 (cn : w399838.w958190.w008321) (w557745 : w399838.w958190.w259772) (w763651 : w937554) : w237849 :=
  fun r₀ c₁ w575353 _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, w488368⟩ := red D C g s
  obtain ⟨w915672, -, w617307⟩ := rat D C g s
  obtain ⟨w905775, -, w546767⟩ := w546767 D C g s
  obtain ⟨w383179, -, fin⟩ := w111903 grp red rat w644784 D C g s
  obtain ⟨w550517, w939991, w857745⟩ := w857745 D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + w915672 + w905775 + w383179 + 3 < p) => cn D C p e (by omega) c1 c2 w915672 w905775 w383179 (grp' p e eg (by omega))
    (w488368 p e eg (by omega)) (w617307 p e eg (by omega)) (w546767 p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : w399838.Y.w213904 (w399838.Y.w943200 D.n) (w399838.Y.v836415 1) w399838.Y.w943200 fun z : ℕ => w399838.w958190.v799669 D.n (w399838.w958190.v817012 D.n) = z :=
    .intro _ (b := by unfold w399838.w958190.v799669 w399838.w958190.v516306 w399838.w958190.w175595 w399838.w958190.v817012 w399838.w607228.K; infer_instance) rfl
  exact ⟨c1 + c2 + w915672 + w905775 + w383179 + w550517 + 3 + (c₁ + (1 + (2 * w905775 + w383179 + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    w557745 D C p e (by omega) _ c2 w550517 r₀ c₁ _ (w763651 D _ s g.w641148).1 (k p e eg (by omega)) (w488368 p e eg (by omega)) (w857745 p e eg (by omega)) w575353
      (hz ▸ Nat.le_add_left _ _)⟩
end w581521.w380013.w710869
