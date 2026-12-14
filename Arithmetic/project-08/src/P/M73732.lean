module
public import P.M24050

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def w698702 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def w370835 (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def w556603 (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (w698702 v x : ℝ) - b * max 0 (w698702 v (x - 1) : ℝ) - c * max 0 (-(w698702 v x) : ℝ))

def w424409 (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), w556603 a b c v x * w370835 v) / finrank ℚ F

def w737083 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def w966096 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, w737083 v (C • W) ∧ v.valuation F (C • W).Δ = 1

def w372882 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, w737083 v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def v405730 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if w966096 v W then 0 else if w372882 v W then 1 else 2

def w233150 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if w966096 v W then 0 else 1) * w370835 v) / finrank ℚ F

def w058268 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (v405730 v W : ℝ) * w370835 v) / finrank ℚ F

def w492091 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, w737083 v (C • W) ∧
    w698702 v (C • W).Δ = n}

def w034069 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w492091 v W : ℝ) * w370835 v) / finrank ℚ F

end w439130.w203918
