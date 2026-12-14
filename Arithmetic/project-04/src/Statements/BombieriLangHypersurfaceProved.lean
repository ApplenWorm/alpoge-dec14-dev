import Statements.BombieriLangHypersurface
import P.M53116
import P.M79390

namespace w702949

theorem w685450 :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w439130.V.w618655.v992012 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w439130.V.w618655.w536890 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w439130.V.w618655.w854558 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.w439130.V.w618655.w913216 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w439130.V.w052580.w172914 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w439130.V.w052580.w187923 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.w439130.V.w052580.w818004 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w439130.V.w052580.w502629 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w439130.V.w052580.w556954 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w439130.V.w052580.w816067 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.w439130.V.w052580.w776944 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.w439130.V.w052580.w736076 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def w093495 {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.w439130.V.w052580.w475708 k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def w885852 {k : Type} [Field k] (V : _root_.w439130.V.w052580.w475708 k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, w885852 (w093495 V) = V) ∧
      ∀ V : _root_.w439130.V.w052580.w475708 k, w093495 (w885852 V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem w218558 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.w439130.w534333.w484235 G :=
  ⟨fun h g k _ _ θ V => h g k θ (w885852 V), fun h g k _ _ θ V => h g k θ (w093495 V)⟩

theorem w981896 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.w439130.w680124.w937632 G :=
  ⟨fun h g k _ _ θ V => h g k θ (w885852 V), fun h g k _ _ θ V => h g k θ (w093495 V)⟩

theorem w040533 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.w439130.w680124.w692478 G :=
  ⟨fun h g k _ _ θ V => h g k θ (w885852 V), fun h g k _ _ θ V => h g k θ (w093495 V)⟩

theorem w947983 : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.w439130.V.w052580.w666077 :=
  ⟨fun h k _ _ V => h k (w885852 V), fun h k _ _ V => h k (w093495 V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @w439130.w534333.w800559) ∧
    ((type_of% @w439130.w680124.w457810) ∧ (type_of% @w439130.w680124.w521295)) ∧
      (type_of% @w439130.V.w052580.w853209)) :=
  and_congr (w218558 _) (and_congr (and_congr (w981896 _) (w040533 _)) w947983)

theorem w765667 : BombieriLangHypersurface.Statement :=
  iff.2 ⟨w439130.w534333.w800559, ⟨w439130.w680124.w457810,
    w439130.w680124.w521295⟩, w439130.V.w052580.w853209⟩

end w702949
