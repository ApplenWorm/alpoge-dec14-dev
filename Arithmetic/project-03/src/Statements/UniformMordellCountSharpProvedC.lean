import Statements.UniformMordellCountSharp
import P.M64130

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w767795

theorem w685450 :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.w439130.w285463.w334086 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.w439130.w285463.v996365 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.w439130.w285463.w461946 :=
  ⟨rfl, rfl, rfl⟩

abbrev w479329 {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.w439130.w285463 F :=
  @_root_.w439130.w285463.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev w804694 {F : Type} [Field F] (C : _root_.w439130.w285463 F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, w804694 (w479329 C) = C ∧ (w479329 C).w236986 = C.genus) ∧
    ∀ C : _root_.w439130.w285463 F, w479329 (w804694 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.w439130.w285463.w190998 G :=
  ⟨fun h F w674330 w399631 C => @h F w674330 w399631 (w804694 C), fun h F w674330 w399631 C => @h F w674330 w399631 (w479329 C)⟩

theorem w118672 : UniformMordellCountSharp.Count ↔ (type_of% @_root_.w439130.w285463.w173159) :=
  points _

theorem w765667 : UniformMordellCountSharp.Count := w118672.mpr _root_.w439130.w285463.w173159

end w767795

end
