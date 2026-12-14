module
public import P.M34589
public import P.M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

def w024467 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = w092630 p K (w317477 p (fun _ : α ⊕ β => n) K) (F l)

def w017432 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β))
  (k θ a : ℕ) (P : w007973 K n (α ⊕ β)), w580950 p K n den num T k θ → P ∈ w271546 p _ K 1 k →
  (∀ k' : ℕ, w500834 n k θ a ≤ k' → w313231 p K n T θ a P ≤ w271546 p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ w271546 p _ K τ γ →
    w313231 p K n T θ a P ≤ w271546 p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def w197960 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β)) (P R : w007973 K n (α ⊕ β)) (u₀ : α),
  w024467 → v483322 → w439130.w966260.w249689.v176865 → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → w445050 p K n (β := β) den ≠ 0 → w580950 p K n den num T k θ →
  P ∈ w271546 p _ K 1 k → R ∈ w271546 p _ K 1 k → w138053 p K n den num (P - w397321 p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, w553117 n k θ a ≤ E → w450973 n k θ a + k * E ≤ k' →
  ∀ X ∈ w313231 p K n T θ a P, ∃ B ∈ w271546 p _ K 1 k', w397321 p K n (β := β) u₀ ^ a * B ∈ w271546 p _ K 1 k' ∧
    w445050 p K n (β := β) den ^ E * (X - w397321 p K n (β := β) u₀ ^ a * B) ∈
      w783971 p K n k' (rel p K n den num) * w271546 p _ K 1 k'

def w841411 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β)) (P : w007973 K n (α ⊕ β)) (Q : w007973 K n σ) (γ : ℝ)
  (A : w007973 K n α) (j : ℕ), w024467 → v483322 → w439130.w966260.w249689.v176865 → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → w445050 p K n (β := β) den ≠ 0 →
  w580950 p K n den num T k θ → P ∈ w271546 p _ K 1 k → j ≤ k → Q ∈ w548977 p _ K 1 γ → γ ≤ k → A ∈ w271546 p _ K 1 k →
  w138053 p K n den num (w445050 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, w771857 n k θ a ≤ E → w692957 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : v174850 fun _ : σ => n, v957260 p 1 I ≤ (θ : ℝ) - 1 →
    w445050 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (w313231 p K n T θ a P ⊔ w783971 p K n k₂ (rel p K n den num)) * w271546 p _ K 1 k₁

def w493294 : Prop := ∀ s n k θ a κ : ℕ, w727626 (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (w007973 K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : w007973 K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → w455595 p K n →
  Q ≠ 0 → Q ∈ w548977 p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : v174850 fun _ : σ => n, v957260 p 1 I ≤ (θ : ℝ) - 1 →
    w445050 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * w271546 p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w445050 p K n (β := β) den ^ E * w199037 p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * w271546 p _ K 1 k₂

end w439130.w966260.w279396
