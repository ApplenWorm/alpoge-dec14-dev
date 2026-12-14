module
public import P.M46181

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain Real Module w351061 Height

open scoped Classical

def w458479 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ w698702 v x) ∧ (v.valuation F x = 1 ↔ w698702 v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < w698702 v x)

def w458836 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    w698702 v (x * y) = w698702 v x + w698702 v y

def w033907 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (w698702 v x) (w698702 v y) ≤ w698702 v (x - y) ∧
      (w698702 v x ≠ w698702 v y → w698702 v (x - y) = min (w698702 v x) (w698702 v y))

def w029112 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    w737083 v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def w185294 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def w426098 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], w966096 v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      w556603 (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def w622246 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * w370835 v) ≤
      finrank ℚ F * log 6

def w000319 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ w966096 v W}.Finite

def w170575 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → w424409 (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ w233150 W + log 6

def w280637 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def w900692 : Prop :=
  w458479 → w458836 → w029112 → w185294 → w426098

def w359398 : Prop := w458479 → w785598 → w193109 → w622246

def w594348 : Prop :=
  w458479 → w762147 → w000319

def w849891 : Prop :=
  w458479 → w762147 → w426098 → w622246 → w000319 → w170575

def w710921 : Prop := w193109 → w280637

def w778872 : Prop :=
  w170575 → w280637 → w193109 → w335231 → w112824

def w684474 : Prop :=
  w170575 → w280637 → w193109 → w187046 → w808740

end w439130.w203918
