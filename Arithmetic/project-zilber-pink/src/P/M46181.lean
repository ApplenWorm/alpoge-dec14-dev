module
public import P.M55949

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain Real Module w351061 Height

def w503695 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(w698702 v x : ℝ)) * w370835 v

def w667333 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(w698702 v x : ℝ)) * w370835 v) ≤ logHeight₁ x

def w542954 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    w698702 v x⁻¹ = -w698702 v x

def w785598 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (w698702 v x : ℝ) * w370835 v) ≤ logHeight₁ x

def w193109 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def w437877 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def w762147 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | w698702 v x ≠ 0}.Finite

def w798063 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      w647290 x ≤ w424409 a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (w698702 v x : ℝ) * w370835 v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (w698702 v (x - 1) : ℝ) * w370835 v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(w698702 v x : ℝ)) * w370835 v)) / finrank ℚ F

def w977571 : Prop :=
  w667333 → w785598 → w437877 → w798063 → w162257 → w335231

def w479711 : Prop :=
  w667333 → w785598 → w437877 → w798063 → v419420 → w187046

end w439130.w203918
