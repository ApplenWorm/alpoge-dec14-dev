import P.M70414

noncomputable section
namespace w439130.w285463
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def w769627 : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def w945100.w749004 (Φ : w945100) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.v265048 E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ v720516 (σ.x.1 ≫ i) s a ∧ v720516 (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def w847648 (γ n : ℕ) (h : w769627) : Prop := ∃ (Φ : w945100) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), w440953 Φ.π Φ.v222264 ∧
    Φ.w606679 (n - 1) ∧ 0 < k ∧ v381033 Φ.v222264 s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.w236986 = γ → P.v838020 = n - 1 → ∃ w, Φ.w749004 s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.w757149 {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.w127933 (l.valuation F).valuationSubring}

def Pair.v579723 {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.w757149, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def w679749 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.w757149.Finite

def w948860 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, w847648 γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.w236986 = γ → P.v838020 = n - 1 →
    h F P ≤ (1 + ε) * P.v579723 + C

def w106897 : Prop := ∃ h, w847648 0 4 h

end w439130.w285463
