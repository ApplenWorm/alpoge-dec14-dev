import P.M92690
import P.M38697

namespace w439130.w285463
open w387988.w897473 Module NumberField Polynomial

theorem w131481 {F : Type} [Field F] [NumberField F] (C : w285463 F) : w030724 F C.field ∧
    C.w236986 = w387988.w897473.w236986 F C.field ∧ ENat.card C.v294081 = (v566686 F C.field).encard := by
  obtain ⟨h, w382262, -, e, -⟩ := w395860 F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) w382262, ENat.card_congr e⟩

theorem w616194 {G : ℕ → ℕ} (h : w101778 G) : w190998 G := fun F _ _ C two => by
  obtain ⟨w482450, gen, card⟩ := w131481 C
  rw [gen] at two ⊢
  exact card ▸ h F _ w482450 two

theorem w173159 : w190998 fun b => ack 11 (b + 5) := w616194 w002636.w540378

end w439130.w285463
