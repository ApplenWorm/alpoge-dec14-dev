import Statements.EffectiveMordell
import P.M92723
import P.M83574

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w822756

theorem w685450 :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.w351061.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.w439130.w845435.w340002 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.w439130.w845435.w877358 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.w439130.w845435.w541206 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.w439130.w845435.w650212 ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.w439130.w180618.w209440 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.w439130.w285463.w334086 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.w439130.w285463.v996365 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.w439130.w285463.w461946 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev w479329 {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.w439130.w285463 F :=
  @_root_.w439130.w285463.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev w804694 {F : Type} [Field F] (C : _root_.w439130.w285463 F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, w804694 (w479329 C) = C ∧ (w479329 C).w236986 = C.genus) ∧
    ∀ C : _root_.w439130.w285463 F, w479329 (w804694 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField w439130.w845435 in
theorem model (G : MvPolynomial (Fin 2) w340002) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve w340002) (x y : C.field),
      Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.w439130.w285463 w340002) (x y : C.field),
      Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.w236986 :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨w479329 C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨w804694 C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K w674330 w399631 i G H hd hδ hG => @h.1 d δ K w674330 w399631 i G H hd hδ ((h.2 _).2 hG)

end w822756

end
