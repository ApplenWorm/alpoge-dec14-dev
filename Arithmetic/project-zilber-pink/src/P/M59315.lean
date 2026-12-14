import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401

open Filter Topology

noncomputable section

def w731930 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ w731930 k x

abbrev w523590 (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (w523590 ι)) : Submodule ℝ (w523590 ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def v592540 (j : ι) (f : w523590 ι) : w523590 ι := fun x => fderiv ℝ f x (Pi.single j 1)

def v887503 (α : ℕ) : List (w523590 ι) → Prop
  | [] => True
  | φ :: L => v887503 α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, v592540 j φ ∈ W (φ :: L) ^ α

def w703200 (S : ℕ) (L : List (w523590 ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ v887503 S L

def w799124 (H : ι → w523590 ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def v463352 (g : w523590 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def w763517 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (w523590 ι)) (H : ι → w523590 ι) (P : Finset (ι → ℝ)), w703200 S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ w799124 H p) → P.card ≤ w731930 3 S

def w008321 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (w523590 ι)) (g : w523590 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), w703200 S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ v463352 g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ w731930 (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end w920401
