import Statements.EffectiveFaltingsCosets
import P.M74223

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace w601852

theorem w685450 :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.w630365.v864631 ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.w630365.w186652 ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.w630365.w756521 ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.w630365.v080867 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w439130.V.w618655.w126701 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w439130.V.w618655.v992012 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w439130.V.w618655.w536890 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w439130.V.w618655.w854558 ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.w439130.w408040.v732650 ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.w387988.w607049.w809924 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.w387988.w430892.v178736 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.w387988.w430892.w728480 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.w387988.w430892.w398704 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.w387988.w430892.v686540 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.w387988.w430892.w913095 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev w155577 {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.w630365.w864268 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev w664189 {K : Type} [Field K] (A : _root_.w630365.w864268 K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev w073271 {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.w630365.w864268.w874488 (K := K) (w155577 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev w864968 {K : _root_.w630365.w186652} {A : _root_.w630365.w864268 K} {m : ℕ}
    (c : A.w874488 m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (w664189 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.w614925, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev w901453 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.w387988.w430892.w473788 ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev w152740 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.w387988.w430892.w473788.w606158 (w901453 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev w017726 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.w387988.w430892.w473788 ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.w049674, ω.glue⟩

abbrev w773117 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.w387988.w430892.w473788 ρ} (G : ω.w606158) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (w017726 ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem w727006 :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.w630365.w881658 := by
  constructor
  · intro h K w674330 A r c
    exact @h K w674330 (w664189 A) r (w864968 c)
  · intro h K w674330 A r c
    exact @h K w674330 (w155577 A) r (w073271 c)

theorem w517735 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.w630365.w765373 a B := by
  constructor
  · intro h g K w674330 A r c
    exact @h g K w674330 (w664189 A) r (w864968 c)
  · intro h g K w674330 A r c
    exact @h g K w674330 (w155577 A) r (w073271 c)

open w439130.V.w618655 w439130.w832602 w387988.w430892 w439130.w276051.w430892 in
theorem w363207 (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.w630365.w765373 a (w300917 a) :=
  w601852.w517735 a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.w387988.w430892.w256949 a B := by
  constructor
  · intro h g k w674330 w399631 r ι ι' w514551 w532452 ρ hρ ω G
    exact @h g k w674330 w399631 r ι ι' w514551 w532452 ρ hρ (w017726 ω) (w773117 G)
  · intro h g k w674330 w399631 r ι ι' w514551 w532452 ρ hρ ω G
    exact @h g k w674330 w399631 r ι ι' w514551 w532452 ρ hρ (w901453 ω) (w152740 G)

open w439130.V.w618655 w439130.w832602 w387988.w430892 w439130.w276051.w430892 in
theorem w895303 (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.w387988.w430892.w256949 a (w300917 a) :=
  w601852.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.w387988.w430892.w517497 a B := by
  constructor
  · intro h g k w674330 w399631 θ r ι ι' w514551 ρ hρ ω G
    exact @h g k w674330 w399631 θ r ι ι' w514551 ρ hρ (w017726 ω) (w773117 G)
  · intro h g k w674330 w399631 θ r ι ι' w514551 ρ hρ ω G
    exact @h g k w674330 w399631 θ r ι ι' w514551 ρ hρ (w901453 ω) (w152740 G)

open w439130.V.w618655 w439130.w832602 w387988.w430892 w439130.w276051.w430892 in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.w387988.w430892.w517497 a (w300917 a) :=
  w601852.list a _

theorem w240895 : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.w439130.w949381.w468242 := rfl

theorem w126571 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.w439130.E.w497490.w472919 := rfl

theorem w898795 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.w439130.E.w497490.w780137 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.w439130.E.w497490.w780137
  rw [w126571]

theorem w550266 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.w439130.E.w933082 := rfl

theorem w712268 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.w439130.E.w815907 := rfl

theorem w402314 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.w439130.E.w305122 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.w439130.E.w305122
  rw [w240895]

theorem w585707 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.w439130.E.w295084 := rfl

theorem w164697 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.w439130.E.w963279 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.w439130.E.w963279
  rw [w585707, w402314, w712268]

theorem w094914 : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.w439130.E.w858269 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.w439130.E.w858269
  rw [w164697, w898795, w550266]

theorem w730607 : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.w439130.w066321 := rfl

theorem w195651 : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.w439130.w148855 := rfl

theorem w433037 : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.w439130.w330191 := rfl

theorem w310562 : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.w439130.w949398 := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.w439130.w949398
  rw [w433037, w195651, w730607]

theorem w786824 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w439130.V.w618655.w126701 := rfl

theorem w942274 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.w439130.V.w618655.w347205 := rfl

theorem w385146 : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.w439130.V.w618655.w235124 := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.w439130.V.w618655.w235124
  rw [w786824, w942274]

theorem w656226 : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.w439130.w832602.w048771 := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.w439130.w832602.w048771
  rw [w385146, w094914, w310562]

theorem w284371 : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.w439130.V.w618655.w126701^[j] _root_.w439130.w832602.w048771)) ∧
      (type_of% @_root_.w439130.w884085.w581994) ∧
      (type_of% @_root_.w630365.w284056) ∧
      (type_of% @_root_.w630365.w000626) ∧
      (type_of% @_root_.w439130.w276051.w430892.w159533) ∧
      (type_of% @_root_.w439130.w276051.w430892.w113449)) := by
  rw [w656226]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [w786824, w727006, w363207 (_root_.w439130.V.w618655.w126701^[5] _root_.w439130.w832602.w048771),
    w895303 (_root_.w439130.V.w618655.w126701^[4] _root_.w439130.w832602.w048771), listSum (_root_.w439130.V.w618655.w126701^[6] _root_.w439130.w832602.w048771)]

theorem w357693 : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.w630365.w120610) ∧
      (type_of% @_root_.w439130.w276051.w430892.w219242)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [w517735, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.w630365.w877580 a B e := by
  constructor
  · intro h g K w674330 A r c
    exact @h g K w674330 (w664189 A) r (w864968 c)
  · intro h g K w674330 A r c
    exact @h g K w674330 (w155577 A) r (w073271 c)

theorem w784237 : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.w630365.w267846) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [w601852.cut]

theorem w118672 : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.w439130.V.w618655.w126701^[j] _root_.w439130.w832602.w048771)) ∧
      (type_of% @_root_.w439130.w884085.w581994) ∧
      (type_of% @_root_.w630365.w284056) ∧
      (type_of% @_root_.w630365.w000626) ∧
      (type_of% @_root_.w439130.w276051.w430892.w159533) ∧
      (type_of% @_root_.w439130.w276051.w430892.w113449)) ∧
      ((type_of% @_root_.w630365.w120610) ∧
      (type_of% @_root_.w439130.w276051.w430892.w219242)) ∧
      (type_of% @_root_.w630365.w267846)) :=
  and_congr w284371 (and_congr w357693 w784237)

theorem w955682 : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  w284371.mpr ⟨fun j => (_root_.w439130.w276051.w430892.w329724 j).1,
    @_root_.w439130.w884085.w581994,
    @_root_.w630365.w284056,
    @_root_.w630365.w000626,
    @_root_.w439130.w276051.w430892.w159533,
    @_root_.w439130.w276051.w430892.w113449⟩

theorem w314313 : EffectiveFaltingsCosets.AckermannBounds :=
  w357693.mpr ⟨_root_.w630365.w120610, _root_.w439130.w276051.w430892.w219242⟩

theorem w754360 : EffectiveFaltingsCosets.CutOutInWeight :=
  w784237.mpr _root_.w630365.w267846

theorem w765667 : EffectiveFaltingsCosets.Statement :=
  ⟨w955682, w314313, w754360⟩

end w601852

end
