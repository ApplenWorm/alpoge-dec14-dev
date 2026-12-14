import P.M80946

noncomputable section

namespace w439130.w893729

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain w285463

variable {F : Type} [Field F] (C : w285463 F)

def w521055 (O : ValuationSubring F) (ν : ℕ) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳) : Prop := IsProper t ∧ GeometricallyReduced t ∧
  IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ (∀ y, ∃ U θ, y ∈ U ∧ w290935 t U θ) ∧
  ∀ (k : Type) [Field k] (s : Spec (.of k) ⟶ Spec (.of O)), {p : Spec (.of k) ⟶ 𝒳 | p ≫ t = s ∧
    ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard ≤ ν

def w459834 (O : ValuationSubring F) (ν : ℕ) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), w521055 C O ν t i

def w433260 [NumberField F] (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (t : C.field) (s : Fin n → C.field)
  (γ : InfinitePlace F → Matrix (Fin n) (Fin n) F) (γ' : FinitePlace F → Matrix (Fin n) (Fin n) F),
  Transcendental F t → LinearIndependent F s →
  Submodule.span F (.range fun j => s j • v440608 F m (D F _ t)) = C.w112251 ∅ m →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → C.v296260 σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, w931088 ((∑ j, γ' v i j • s j) • v440608 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace F, Real.log (v (γ' v).det) ≤ h

def w714041 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : w285463 F) (C' : w285463 E) (p : C'.X ⟶ C.X)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d → C.w236986 = g →
  v624124 p → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, w459834 C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    w433260 C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

end w439130.w893729
