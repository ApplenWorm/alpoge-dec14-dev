import Statements.UniformMordellCountSharp
import P.M25770

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w138221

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

theorem w395860 :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.w351061.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.w387988.w897473.w027929 ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.w387988.w897473.v319926 ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.w439130.w839823.w451595 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem w218559 {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.w387988.w897473.w887255 G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.w439130.w285463.w396448 G :=
  ⟨fun h F w674330 w399631 C hg hc =>
    (@h F w674330 w399631 (w804694 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (w218559 P t y).mp c.1, c.2⟩,
   fun h F w674330 w399631 C hg hc =>
    (@h F w674330 w399631 (w479329 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (w218559 P t y).mpr c.1, c.2⟩⟩

theorem w118672 : UniformMordellCountSharp.Model ↔ (type_of% @_root_.w439130.w285463.w856920) := by
  unfold UniformMordellCountSharp.Model
  rw [w395860.2.2.2]
  exact model _

theorem w765667 : UniformMordellCountSharp.Model := w118672.mpr _root_.w439130.w285463.w856920

end w138221

end
