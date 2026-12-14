import P.M05916
import P.M42675
set_option autoImplicit false

namespace w341306
open MvPolynomial
theorem w405305 : w711768 := fun _ A _ F =>
  ⟨v011509.v122109 F, fun g h => v011509.mul g h F, fun g _ => v011509.hom g F, fun a g _ => v011509.w479638 g F a, v011509.w347583 F,
    fun _ _ f => ⟨fun g => v011509.v182749 g F f, fun Y => v011509.w741975 Y F f, fun I => Matrix.ext fun q r => v011509.w713064 F f r.1 r.2 (I q), v011509.w878027 F f, v011509.w961677 F f⟩,
    fun Y I q => v011509.co Y F (I q), fun g x j => v011509.w827766 g F (RingHom.id A) x j, fun S g => v011509.v121055 g F S,
    fun _ _ _ D => ⟨v011509.w685942 F D, fun _ H α o => H fun z => o ((v011509.w685942 F D α).trans (by rw [z, map_zero])), fun g => v011509.w107538 g F D fun p => v011509.w685942 p D,
      fun g => (v011509.w107538 g.val F D (Δ := w106649 D) fun p => v011509.w685942 p D).trans (congrArg _ (by
        rw [v089970, v011509.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end w341306
