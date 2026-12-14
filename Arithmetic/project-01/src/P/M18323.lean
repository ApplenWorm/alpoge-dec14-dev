import P.M13018

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194

variable {N : ℕ}

inductive v887503 (S : Set (v506607 N)) : ℝ → v506607 N → v506607 N → Prop
  | refl (p : v506607 N) (c : ℂ) : c ≠ 0 → v887503 S 0 p (c • p)
  | step (L : ℝ) (p : v506607 N) (X : ℂ → v506607 N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → v887503 S L p (X 0) →
        v887503 S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def w910908 (S Δ : Set (v506607 N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, v887503 S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def w710125 : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (v506607 M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  w161815 S → w910908 S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.w715738, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.w715738, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.w292626 x D

def w180877 : Prop := w915377 → w889430 → w710125

end w439130.w772194
