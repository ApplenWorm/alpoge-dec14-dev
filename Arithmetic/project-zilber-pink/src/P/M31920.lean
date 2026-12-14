import P.M14407
import P.M86607
import P.M09601
import P.M95365
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 K A
open w933418 (w940399 v159054 v083616 w289150)
variable {D : w063846} {C : D.v410370} {p d M M' M'' : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q : w300491 e} {α : w427199 D.n ℚ} {η : w427199 D.n (w119390 p)}
  {a : w289150 e.w C e.s M} {b : w289150 e.w C e.s M'} {c c' : w289150 e.w C e.s 3} {h h' : w427199 e.s.N ℂ} {φ : b.R →+* a.R} {Γ : w427199 e.s.N a.R}
theorem w138531 (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w450873) : w786381 (w185926 := (w399838.Y.v836415 12)) (Sₜ := w399838.Y.w632472.top) fun e _ => w199358 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w422338 ty nat w656176 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨w915672, h3⟩ := w289932 w109143 g.hH.1
  obtain ⟨w905775, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + w915672 + w905775, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := w644784.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ v387606 (by omega) (w569586 e.tow681938), fun M a m x => (h2 ⊤ p _ v387606 (by omega) (w569586 e.tow681938) _ _ _ (v014755 m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨w915672, h3, w459257 v387606 (by omega) w.2.1⟩, w644784,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : w199358 e)
include E
end w581521.w380013.w990750
