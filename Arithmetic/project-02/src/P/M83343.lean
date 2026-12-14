import P.M20387
import P.M82275
import P.M99564
import P.M05499

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def v511422 : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def w954225 [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, w039318 O d (B i) (θ i)) ∧
  (∀ W, w652623 O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), w895589 O (v511422 O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → w929671 O d B θ ch fun i => h i

end

def w039731 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (v996365 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, w290935 t U θ → ∃ B θ', w039318 O d B θ' ∧ (B : Set C.field) = e '' v124024 U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ v124024 U, w784698 y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ v124024 U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def w581898 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → w111095 C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), w954225 O d B θ ch s

def w949151 : Prop := w699490 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), w954225 O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, w799124 d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, v359387 O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → w929671 O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def w884780 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : w209440 F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ w236986 w687479 K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.v542217 F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  w954225 O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (w236986 w687479 K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ w308266 C X (w236986 w687479 K) l ν m

def w537366 : Prop := w303889.w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n) (X : Frame w687479 K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ w236986 w687479 K → (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → P.v542217 F X.x →
    w111095 C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (w236986 w687479 K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        w308266 P X (w236986 w687479 K) l ν m

end w439130.w893729.Scheme
