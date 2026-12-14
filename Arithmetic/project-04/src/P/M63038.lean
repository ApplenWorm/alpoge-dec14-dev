import P.M19671
import P.M45545
import P.M36075
import P.M89480

set_option autoImplicit false
noncomputable section
namespace w258468.S
open MvPolynomial IntermediateField Set GT Module
open w803620 (w558999 w046856 w170348 v021549 v810589)
open w803620.v893965 (v468098)
open w955610 (w001567)
open Fintype (card)
def w195832 : Prop := w046856 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def w007594 : Prop := w558999 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def w465822 : Prop := w558999 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, w848704.w508020 univ Z
def w497402 (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := w558999 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  v468098 δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def w390524 (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def w665212 : Prop := w497402 fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, w001567 k w = Ideal.span {R} ∧ R.degreeOf none = w390524 k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def w803537 : Prop := w872511.w380666 → w497402 fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], w909576 k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def w022064 {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def w164187 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → v021549 k K → v810589 F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := w022064 β fun o l => p (i o l); let w' : Option σ → L := w022064 (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → w001567 k η ≤ w001567 k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → w390524 F w' ≤ w390524 k w →
    w909576 k (adjoin k (range w)) → w909576 F (adjoin F (range w'))
def w305891 : Prop := w558999 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => w022064 β fun o l => p (i o l); v021549 k L → w848704.w508020 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ w390524 k (w p) ∧
      w909576 k (adjoin k (range (w p)))}).Subsingleton
def w611102 : Prop := w872511.w380666 → w497402 fun k L _ _ _ N δ _ => {W : IntermediateField k L | w909576 k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := w872511.w380666 → w803620.v006515 → w611102 → w872511.w915357
def w886509 : Prop := w872511.w380666 → w872511.w915357 → w872511.w259511
end w258468.S
