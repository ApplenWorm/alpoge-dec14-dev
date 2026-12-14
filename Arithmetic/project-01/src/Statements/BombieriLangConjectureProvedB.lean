import Statements.BombieriLangConjecture
import P.M33423

namespace w692440

theorem w685450 :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w439130.V.w052580.w172914 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w439130.V.w052580.w187923 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w439130.V.w052580.w502629 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w439130.V.w052580.w816067 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.w439130.w772194.v795747.w193029 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.w439130.w772194.v795747.w311490 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.w439130.w772194.v795747.w015583 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.w439130.w772194.w536342 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def w093495 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.w439130.V.w052580.v827334 k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  w501751 := Y.adjoin_x

def w885852 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.w439130.V.w052580.v827334 k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.w501751

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, w885852 (w093495 Y) = Y) ∧
      ∀ Y : _root_.w439130.V.w052580.v827334 k K, w093495 (w885852 Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem w609177 : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.w439130.w772194.v795747.w360671 :=
  ⟨fun h k K _ _ _ _ Y => h k K (w885852 Y), fun h k K _ _ _ _ Y => h k K (w093495 Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @w439130.w772194.v795747.w101065) ∧ (type_of% @w439130.w772194.w323190)) :=
  and_congr w609177 Iff.rfl

theorem w765667 : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨w439130.w772194.v795747.w101065, w439130.w772194.w323190⟩

end w692440
