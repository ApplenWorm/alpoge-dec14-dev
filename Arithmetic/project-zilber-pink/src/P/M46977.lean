import P.M23661
import P.M04431
import P.M22991
import P.M67857

set_option autoImplicit false
namespace w399838.w881619.w345090
open w581521

theorem v233276 (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (w357546 : v568754.w846000) (w131407 : B.w645653) (n1 : w810138.F.w966260) (a : v274497) (b : w057328) : w542560 :=
    fun n L J M s m w942729 M0 w654583 l r θ ζ w097175 => by
  have w524794 := F.w074002.w267204 w097175 (w001584 s)
  have e : v519074 L J θ M fun ω => w927159 (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = w059429 Γ W → w059429 (w499190 L J M) S = S := by
      rintro W rfl
      exact v568754.w341202.2 fun γ h => v568754.w341202.1 (v568754.w573963 (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m w942729 M0 w654583 l r θ ζ w097175).2 Γ (Q.w365333 (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := w838303 L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => v005280 L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m w942729 M0 w654583 l r θ ζ w097175, e, Q.H.w082701 (D := ⟨n, L, J, m⟩) lv fr ho w357546 w131407 n1 w942729.1 M0 w524794 (a n L J M (w927159 s) m
    ⟨w942729.1.trans (w001584 s), fun i j k => (w942729.2 i j k).trans (by exact_mod_cast w001584 s)⟩ M0 w654583 (l.trans (w001584 s)) r θ ζ w524794) e⟩
end w399838.w881619.w345090
