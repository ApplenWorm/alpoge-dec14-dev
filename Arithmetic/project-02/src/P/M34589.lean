module
public import P.M99312

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

def w588920 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : v174850 dep) : ℕ := Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) I

def w078326 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (v174850 dep) :=
  (w563870 (p := p) (dep := dep) b).toFinset

def w861882 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (v174850 dep) :=
  (w078326 p dep t).filter fun I => v957260 p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w082873 {ζ : Type} (k : ℕ) (R : w007973 K n ζ) : w007973 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((w317477 p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - w724118 p a)) *
    ev K _ (fun w => w317477 p (fun _ : Option ζ => n) K (some w) * w588920 n (w317477 p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w313231 {ι : Type} (T : w007973 K n ι →ₗ[K] w007973 K n ι) (θ a : ℕ) (P : w007973 K n ι) : Submodule K (w007973 K n ι) :=
  Submodule.span K {x | ∃ I : v174850 fun _ : ι => n, v957260 p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure w580950 (T : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = w445050 p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ w271546 p _ K τ γ →
    T A ∈ w271546 p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  w717044 : ∀ (b : ℕ) A, θ ≤ b → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
    w445050 p K n (β := β) den ^ (n * (b - θ)) * T A ∈ w717044 p K n θ b (rel p K n den num) * w271546 p _ K 1 (b + n * c * b : ℕ)
end

def w110723 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def w553117 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def w450973 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def w771857 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def w692957 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def w500834 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def w727626 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : v129527 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ w548977 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ w199037 p dep K h ∈ w652669 p (2 * S) Q

end w439130.w966260.w279396
