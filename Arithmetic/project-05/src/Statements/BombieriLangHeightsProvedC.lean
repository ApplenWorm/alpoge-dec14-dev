import Statements.BombieriLangHeights
import P.M15044

namespace w193599

theorem w685450 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w439130.V.w618655.v992012 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w439130.V.w618655.w536890 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w439130.V.w618655.w854558 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.w439130.V.w618655.w913216 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.w439130.V.w618655.w440010 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w439130.V.w052580.w556954 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.w351061.Pair :=
  @_root_.w351061.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def w198492 (P : _root_.w351061.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.w501751 P.n P.w107538 P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, w198492 (toPair P) = P) ∧ ∀ P, toPair (w198492 P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem w219360 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.w439130.w534333.w910345 G :=
  ⟨fun h g P => h g (w198492 P), fun h g P => h g (toPair P)⟩

theorem w420559 : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @w439130.w534333.w684304) :=
  ⟨fun h {P m k f} => h (w198492 P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @w439130.w534333.w206605) ∧
    (type_of% @w439130.w534333.w684304)) :=
  and_congr (w219360 _) w420559

theorem w765667 : BombieriLangHeights.WithForms :=
  iff.2 ⟨w439130.w534333.w206605, @w439130.w534333.w684304⟩

end w193599
