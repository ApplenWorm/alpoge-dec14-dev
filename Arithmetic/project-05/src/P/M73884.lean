module
public import P.M53298
public import P.M77983

@[expose] public section

noncomputable section
namespace w439130.V.v651840
open Polynomial w850248

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def w352120 (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def w024565 (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ w457383 : Finset M, (∀ g ∈ w457383, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ w457383, w352120 O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, w352120 O strict D' g
end Defs

def w157996 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, w352120 O strict D (f.coeff i / f.coeff j)) → w352120 O strict D x

def w691154 : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def w878579 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def w089210 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ w457383 : Finset M, (∀ g ∈ w457383, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ w457383, w352120 O strict D g) →
    w352120 O strict D x

def w541742 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, w024565 O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def w045834 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, w024565 O K₀ ⊤

structure w267866 (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : v294081 K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] w267866.field

def w267866.size {K : Type} [Field K] (σ : w267866 K) (g : K) : ℝ := σ.w (σ.z.val g)

def w267866.w077896 {K : Type} [Field K] (σ : w267866 K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def w275202 : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → w267866 K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def w771384 {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, w186033 κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def w603589 {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def w357287 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → w693344 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ w693344 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = w693344 D (Function.update τ a g) / w693344 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, w352120 O (O.valuation (τ a) ≠ 1) (D' a) g

def w980099 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → w771384 κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ w603589 κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : w267866 K, σ.w077896 G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (w693344 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (w693344 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def w353913 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → w101243 κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, w693344 D τ ≠ 0 ∧ ∀ a, τ a ∈ w603589 κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : w267866 K, σ.w077896 G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (w693344 D (Function.update τ a u) / w693344 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (w693344 D (Function.update τ a u) / w693344 D τ) < 1)

def w995348 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def w864623 : Prop := w157996 → w691154 → w878579 → w089210
def w175870 : Prop := w248227 → w541742
def w347219 : Prop := w089210 → w541742 → w045834
def w457943 : Prop :=
  w248227 → w469660 → w995348 → w275202 → w357287 → w045834 → w980099
def w990493 : Prop := w995348 → w275202 → w357287 → w089210 → w353913

theorem w768735 (dual : w248227) (ext : w469660) (simple : w157996)
    (w560302 : w691154) (w305471 : w878579) (limit : w275202) (lift : w995348) (w814347 : w357287)
    (w363672 : w864623) (step : w175870) (top : w347219) (w151690 : w457943)
    (bound : w990493) : w980099 ∧ w353913 :=
  ⟨w151690 dual ext lift limit w814347 (top (w363672 simple w560302 w305471) (step dual)),
    bound lift limit w814347 (w363672 simple w560302 w305471)⟩

end w439130.V.v651840
