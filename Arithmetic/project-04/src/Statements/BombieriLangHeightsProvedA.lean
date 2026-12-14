import Statements.BombieriLangHeights
import P.M28944
import P.M71396

namespace w623813

theorem w685450 :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w439130.V.w618655.v992012 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w439130.V.w618655.w536890 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w439130.V.w618655.w854558 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.w439130.V.w618655.w440010 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w439130.V.w052580.w172914 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w439130.V.w052580.w187923 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.w439130.V.w052580.w818004 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w439130.V.w052580.w502629 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w439130.V.w052580.w556954 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w439130.V.w052580.w816067 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.w439130.V.w052580.w776944 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.w439130.v518328.v655071 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.w439130.v518328.v999155 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.w439130.w772194.v506607 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.w439130.w772194.w450912 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.w439130.w772194.v795747.w193029 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.w439130.w772194.v795747.w311490 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.w439130.w772194.v795747.w015583 ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.w439130.w494928.v080867 ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.w439130.w494928.w232148 ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.w439130.w494928.v439092 ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.w439130.w494928.v064836 ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.w439130.w680124.w097496 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def w620983 {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.w439130.v518328.w379801 M :=
  @_root_.w439130.v518328.w379801.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def w434703 {M : ℕ} (X : _root_.w439130.v518328.w379801 M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, w434703 (w620983 X) = X) ∧
    ∀ X : _root_.w439130.v518328.w379801 M, w620983 (w434703 X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem w872054 {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.w439130.w772194.v887503 S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem w103298 {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.w439130.w772194.w910908 S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (w872054 S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (w872054 S L p q).1 hL.2⟩⟩

theorem w128829 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.w439130.w680124.w175543 G :=
  ⟨fun h g M r m B e X => h g M r m B e (w434703 X),
    fun h g M r m B e X => h g M r m B e (w620983 X)⟩

theorem w981896 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.w439130.w680124.w535252 G :=
  ⟨fun h g M X => h g M (w434703 X),
    fun h g M X => h g M (w620983 X)⟩

theorem w642704 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.w439130.w680124.w062880 G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨w620983 X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨w434703 X, hX⟩⟩

theorem w240635 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.w439130.w680124.w588208 G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy w574403 => h g M E hM hE F σ θ hθ y hy (w574403.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (w103298 _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy w574403 => h g M E hM hE F σ θ hθ y hy (w574403.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (w103298 _ _).1 h3⟩)⟩

theorem w195689 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.w439130.w101341.w535252 G :=
  ⟨fun h g M r e B X => h g M r e B (w434703 X),
    fun h g M r e B X => h g M r e B (w620983 X)⟩

theorem w570619 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.w439130.w101341.w062880 G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨w620983 X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨w434703 X, hX⟩⟩

theorem w060825 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.w439130.w101341.w588208 G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((w103298 _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((w103298 _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @w439130.w680124.v538031) ∧
      (type_of% @w439130.w680124.w225906) ∧
      (type_of% @w439130.w680124.w156835) ∧
      (type_of% @w439130.w680124.w942444) ∧
      (type_of% @w439130.w101341.w225906) ∧
      (type_of% @w439130.w101341.w156835) ∧
      (type_of% @w439130.w101341.w942444)) :=
  and_congr (w128829 _) (and_congr (w981896 _) (and_congr (w642704 _) (and_congr (w240635 _)
    (and_congr (w195689 _) (and_congr (w570619 _) (w060825 _))))))

theorem w765667 : BombieriLangHeights.FromEquations :=
  iff.2 ⟨w439130.w680124.v538031, w439130.w680124.w225906, w439130.w680124.w156835, w439130.w680124.w942444, w439130.w101341.w225906, w439130.w101341.w156835, w439130.w101341.w942444⟩

end w623813
