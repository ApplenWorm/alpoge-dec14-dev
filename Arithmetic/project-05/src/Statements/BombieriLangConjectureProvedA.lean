import Statements.BombieriLangConjecture
import P.M15044

namespace w453711

theorem w685450 :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w439130.V.w618655.v992012 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w439130.V.w618655.w536890 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w439130.V.w618655.w854558 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.w439130.V.w618655.w913216 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w439130.V.w052580.w172914 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w439130.V.w052580.w187923 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.w439130.V.w052580.w818004 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w439130.V.w052580.w502629 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w439130.V.w052580.w556954 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w439130.V.w052580.w816067 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.w439130.V.w052580.w776944 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.w439130.V.w052580.w736076 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def w093495 {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.w439130.V.w052580.w475708 k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def w885852 {k : Type} [Field k] (V : _root_.w439130.V.w052580.w475708 k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, w885852 (w093495 V) = V) ∧
      ∀ V : _root_.w439130.V.w052580.w475708 k, w093495 (w885852 V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem w727051 : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.w439130.V.w052580.w610358 :=
  ⟨fun h k _ _ V => h k (w885852 V), fun h k _ _ V => h k (w093495 V)⟩

theorem w219360 (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.w439130.V.w052580.w513902 G :=
  ⟨fun h g k _ _ θ V => h g k θ (w885852 V), fun h g k _ _ θ V => h g k θ (w093495 V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @w439130.w534333.w602599) ∧ (type_of% @w439130.w534333.w805179)) :=
  and_congr w727051 (w219360 _)

theorem w765667 : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨w439130.w534333.w602599, w439130.w534333.w805179⟩

end w453711
