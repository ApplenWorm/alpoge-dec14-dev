module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v386368
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

def w622015 {σ : Type} (ν : Type) (S : v750023 σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def w929308 {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : v750023 σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def w874991 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : v750023 σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.w588642 c (x ∘ .inl) →
    w991101 (w622015 ν S) (w929308 ρ S) (Sum.elim c x)

def w555342 : Prop := w728494 → w955944 → ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : v750023 σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), w991101 (w622015 ν S) (w929308 ρ S) (Sum.elim c x) → w991101 S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      w440010 w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.v456095 (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      w991101 (w622015 ν S) (w929308 ρ S) w ∧ w991101 S.U S.H (w ∘ .inl) ∧ ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def w812021 : Prop := ∀ (G : ℕ → ℕ), v074912.v961944 G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : v750023 σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → S.v074912 g →
  w991101 (w622015 ν S) (w929308 ρ S) w → w991101 S.U S.H (w ∘ .inl) →
    (∀ j, w854558 (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, w854558 (G (2 * g)) (S.v456095 (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def w377997 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def w861080 : Prop := w866641 → w377997 → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : v750023 σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.v456095 (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, w854558 g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, w854558 g₀ (S.v456095 (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      v686540 g₀ X (S.v456095 c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end w439130.v262029.w374723.Field.v386368
