import Statements.UniformMordellCount
import P.M51105
import P.M83574

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w282237

theorem w685450 :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w439130.V.w618655.w126701 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.w439130.w285463.w334086 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.w439130.w285463.v996365 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.w439130.w285463.w461946 :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev w479329 {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.w439130.w285463 F :=
  @_root_.w439130.w285463.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev w804694 {F : Type} [Field F] (C : _root_.w439130.w285463 F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, w804694 (w479329 C) = C ∧ (w479329 C).w236986 = C.genus) ∧
    ∀ C : _root_.w439130.w285463 F, w479329 (w804694 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.w439130.w285463.w190998 G :=
  ⟨fun h F w674330 w399631 C => @h F w674330 w399631 (w804694 C), fun h F w674330 w399631 C => @h F w674330 w399631 (w479329 C)⟩

end w282237

end
