module
public import P.M91212
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655

public theorem w832971 : w621228 := by
  intro G E s s' ι _ w T off F _ x hG hS w977455 hy hoff hw hx h0
  have hmono : ∀ {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ}, e ≤ e' → v992012 e P → v992012 e' P :=
    fun he hP => ⟨hP.1.trans he, hP.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  have hw' : ∀ l, w854558 (s + s') E.y (w l) := fun l => by
    obtain ⟨H, hH, hb, h⟩ := w977455.2.2 l
    exact ⟨H, hH, hmono (Nat.le_add_right _ _) hb, h⟩
  obtain ⟨H, hH, hb, w579418⟩ := hS.1.2.2.2.2.2.2.2.2.1 E (s + s') ι w T off hy hw'
    (hmono (Nat.le_add_left _ _) hoff) hw
  exact ⟨H, hH, hmono (hG.w324033 (i := 1) (by norm_num) le_rfl) hb, w579418 F x hx h0⟩

end w439130.w611278.w960669
