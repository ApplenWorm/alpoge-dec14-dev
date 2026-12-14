import P.M33361
import P.M78056

namespace w439130.w285463
open w387988.w897473 Module NumberField Polynomial

def w396448 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F), 2 ≤ C.w236986 →
  G C.w236986 < ENat.card C.v294081 → ∃ (P : F[X][X]) (t y : C.field), w887255 P t y ∧ w387988.w897473.w027929 P (G C.w236986) ∧
    v319926 P ≤ G (C.w236986 + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem w731238.w265778 (w : w731238) {F : Type} [Field F] [NumberField F] (C : w285463 F) : w030724 F C.field ∧
    C.w236986 = w387988.w897473.w236986 F C.field ∧ ENat.card C.v294081 = (v566686 F C.field).encard := by
  obtain ⟨h, w382262, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) w382262, ENat.card_congr e⟩

theorem w424218 (w : w731238) {G : ℕ → ℕ} (h : w101778 G) : w190998 G := fun F _ _ C two => by
  obtain ⟨w482450, gen, card⟩ := w.w265778 C
  rw [gen] at two ⊢
  exact card ▸ h F _ w482450 two

theorem w324932 (w : w731238) {G : ℕ → ℕ} (h : w669514 G) : w396448 G := fun F _ _ C two many => by
  obtain ⟨w482450, gen, card⟩ := w.w265778 C
  rw [gen] at two many ⊢
  exact h F _ w482450 two (card ▸ many)

end w439130.w285463
