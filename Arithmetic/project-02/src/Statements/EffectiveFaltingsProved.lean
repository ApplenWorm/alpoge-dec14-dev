import Statements.EffectiveFaltingsDefinitions
import P.M74759
import P.M86270

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w490576

open w439130.V.w618655 w439130.w832602 w387988.w430892 w439130.w276051.w430892 in
theorem w912515 (a : ℕ → ℕ) : w300917 a = fun g d => a (g + d) := rfl

theorem w118672 : EffectiveFaltings.AbelianSetting.OffCosetsWith (w439130.V.w618655.w126701^[5] w439130.w832602.w048771)
      (fun g d => w439130.V.w618655.w126701^[5] w439130.w832602.w048771 (g + d)) ↔
    (type_of% @_root_.w630365.w000626) := by
  rw [w912515]
  exact w456112.w517735 _ _

theorem w269560 : EffectiveFaltings.StatementWith (w439130.V.w618655.w126701^[5] w439130.w832602.w048771) :=
  ⟨(w439130.w276051.w430892.w329724 5).1, w118672.mpr _root_.w630365.w000626,
    fun b => w439130.w884085.w581994 5 b⟩

theorem w765667 : EffectiveFaltings.Statement :=
  ⟨⟨_, w269560⟩, w456112.w727006.mpr _root_.w630365.w284056⟩

end w490576

end
