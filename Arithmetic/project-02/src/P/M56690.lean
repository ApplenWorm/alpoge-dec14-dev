module
public import P.M36031

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

def w126998 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  w647678 n (D * w588920 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def w347211 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (w007973 K n ι)),
  (∀ j < n, D.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (w588920 n D).coeff j ∈ w271546 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-w588920 n D).coeff j ∈ w271546 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w790259 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (w649324 p K n (β := β) den).coeff j ∈ w271546 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ w271546 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w186466 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : w300491 p κ (w007973 K n ι)) (i : κ)
  (Z : WittVector p (w007973 K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ w712334 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w961100 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (v805014 p K n den num (.inr l)).coeff j ∈
      w712334 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * w271546 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def w706934 : Prop := w347211 → w790259 → w186466 → w961100

def w831616 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : w007973 K n (α ⊕ β)),
  0 < n → w445050 p K n (β := β) den ≠ 0 → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
  ∑ I ∈ w078326 p (fun _ : α ⊕ β => n) b, D p K I A * ((w649324 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - w724118 p I)) * ev K _ (v805014 p K n den num) (monomial I 1)) = 0

def w180145 : Prop := w126998 → w831616

def w518688 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : w007973 K n α) (A : w007973 K n (α ⊕ β)),
  v209279 p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * v209279 p K n den num t A

def w721636 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  v209279 p K n den num t 1 = w445050 p K n (β := β) den ^ (n * t)

def w524374 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : w007973 K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ w271546 p _ K τ γ →
    v209279 p K n den num t A ∈ w271546 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def w768826 : Prop := w347211 → w790259 → w524374

def w376244 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → w445050 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : w007973 K n (α ⊕ β)), t ≤ b → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
    w445050 p K n (β := β) den ^ (n * (b - t)) * v209279 p K n den num t A ∈
      w717044 p K n t b (rel p K n den num) * w271546 p _ K 1 (b + n * c * b : ℕ)

def w478137 : Prop := w831616 → w961100 → w790259 → w376244

end w439130.w966260.w279396
