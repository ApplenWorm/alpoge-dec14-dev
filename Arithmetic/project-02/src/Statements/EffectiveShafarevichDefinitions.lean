import Statements.EffectiveShafarevich
import P.M07611

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace w788194

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.w439130.w285463 F :=
  @_root_.w439130.w285463.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev w761608 {F : Type} [Field F] (C : _root_.w439130.w285463 F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, w761608 (toC C) = C) ∧
    ∀ C : _root_.w439130.w285463 F, toC (w761608 C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem w685450 :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.w351061.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.w439130.w250134.w779398 ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.w439130.w250134.w969218 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.w439130.w285463.w334086 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.w439130.w285463.v996365 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.w439130.w285463.w461946 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.w439130.w285463.v176223 A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (w761608 C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.w439130.w285463.v176223 (fun b => ack 28 (b + 5)) := small _

end w788194
end
