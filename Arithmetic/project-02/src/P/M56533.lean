import P.M41286

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace w439130.w705092.w541206
open Cone

def w332347 : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def v878938 : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : w569116 O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.v225906 →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ v804745 O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def v150027 : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : w569116 O g) (D' : w569116 L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.v225906 → D'.v225906 → D'.v645707 → (D.map O.subtype).v463352 D' 1 Φ →
    (∀ p ∈ w767092 g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).w839332

def w779380 : Prop := ∀ g S₀ Q co cell, 0 < g → w012522 g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : w569116 L g, C.w232148 S₀ → (Q.w884527 (C.v812463 co) ↔ C.w184541 fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.v812463 co p ∈ S) → ∃ C₀ : w569116 S g, C₀.w232148 S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.v149832 (C.v812463 co) → ∃ (r : ℕ) (C' : Fin r → w569116 L g), C.w220208 C')) ∧
  (∀ C C' : w569116 L g, C.v225906 → C'.v225906 → C.v645707 → C'.v645707 → C.w658876 = C'.w658876 → C.v812463 co = C'.v812463 co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : w569116 L g) S, IsUnit (small g : O) → D.v225906 → D.v645707 → D.w658876 = cell S →
    (∀ p, D.v812463 co p ∈ O) → ∃ D₀ : w569116 O g, D₀.v225906 ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.v812463 co) (Q.δ S l)) = 1) ↔ D₀.w184541 fun _ : Unit => 1)

def w110070 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : w569116 R g), 0 < g → C.v225906 →
  (∀ (μ : Rˣ) C' D' S b, C.w644832 μ C' → D.w644832 μ D' → C.w869807 S b D → ∃ b', C'.w869807 S b' D') ∧
  (∀ μ Φ, D.v225906 → C.v463352 D μ Φ → (C.w184541 fun _ : Unit => 1) → D.w184541 fun _ : Unit => 1) ∧
  ((C.w184541 fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).w839332)

def w506390 : Prop := w717738 System.v602443

def v761457 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ v746865.v834982 E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def w103153 : Prop := ∀ g S₀ Q co cell, 0 < g → w012522 g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : w569116 F g) (S : Set (FinitePlace F)), C.w232148 S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : w569116 O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.v225906 ∧ D.w184541 (fun _ : Unit => 1) ∧ C.v463352 (D.map O.subtype) μ Ψ) →
    Q.w085875 (C.v812463 co) S

def w736846 : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : w166840 X n)
  (V : w166840 Y 1) (ι : Y → X) (A : v298554 X) (ψ θ : X → ℝ), U.w169128 → V.w169128 → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.w418478 fun y => U.p (ι y) i) → U.w021741 ψ → U.w021741 θ → U.Le 0 θ → A.v225917 U ψ →
  A.w768802 U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def w283650 : Prop := w506390 ∧ w746099 ∧ w409829 ∧ w867137

end w439130.w705092.w541206
