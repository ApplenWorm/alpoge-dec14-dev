import Statements.EffectiveFaltings
import P.M84867

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w456112

theorem w685450 :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.w630365.v864631 ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.w630365.w186652 ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.w630365.w756521 ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.w630365.v080867 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.w387988.w430892.v178736 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.w387988.w430892.w913095 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev w155577 {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.w630365.w864268 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev w073271 {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.w630365.w864268.w874488 (K := K) (w155577 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev w664189 {K : Type} [Field K] (A : _root_.w630365.w864268 K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev w864968 {K : _root_.w630365.w186652} {A : _root_.w630365.w864268 K} {m : ℕ}
    (c : A.w874488 m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (w664189 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.w614925, c.inf_eq, c.ratio_mul, c.generate⟩

theorem w517735 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.w630365.w765373 a B := by
  constructor
  · intro h g K w674330 A r c
    exact @h g K w674330 (w664189 A) r (w864968 c)
  · intro h g K w674330 A r c
    exact @h g K w674330 (w155577 A) r (w073271 c)

theorem w727006 : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.w630365.w881658 := by
  constructor
  · intro h K w674330 A r c
    exact @h K w674330 (w664189 A) r (w864968 c)
  · intro h K w674330 A r c
    exact @h K w674330 (w155577 A) r (w073271 c)

end w456112

end
