import P.M71588

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

def w948928 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (w056039 ι φ s) ≤ w093005 k ∧ Fintype.card (w844196 κ φ s) ≤ w093005 k ∧ Fintype.card φ ≤ w093005 k ∧ n ≤ w093005 k ∧ s ≤ w093005 k ∧
    k < w093005 k ∧ 1 ≤ k

def w118186 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (w993658 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → w949381.w776062 s k w993658 J z ρ u g τ γ → M ≠ 0 → v023688 M ≤ k * J →
  (∀ l, 0 ≤ w232697 (s := s) n k τ u l ∧ w232697 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ w093005 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      v023688 (eval z (u j f)) ≤ (w885182 k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ w451514 k γ j ∧
    w451514 k γ j + 1 / (w093005 k : ℝ) ≤ ∑ f, g j f * (v023688 (eval z (u j f)) / (w885182 k * J))) ∧
  M' s z u M ≠ 0 ∧ v023688 (M' s z u M) ≤ (w093005 k : ℝ) * (w885182 k * J)

def w347913 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (w993658 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ w993658 →
    w949381.w776062 s k w993658 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10 →
  ∀ l : w056039 ι φ s, e' n k q J τ z u l * Real.log q ≤ w232697 n k τ u l * (w885182 k * J) ∧
    Q' * (v023688 (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ w885182 k * J

def w079255 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (w993658 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ w993658 →
    w949381.w776062 s k w993658 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (w885182 k * J) ^ 10 →
  (∀ i : w844196 κ φ s, v665907 (w093005 k) Q' (w885182 k * J) (w913770 n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (w913770 n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (w024830 s j f) = eval z (u j f)

def w158038 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (w993658 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → w949381.w776062 s k w993658 J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', w093809 q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      w949381.w071004 n s (w093005 k) p z' (w913770 n k τ ρ u) (fun j f => X (w024830 s j f)) g (w232697 n k τ u) (w451514 k γ)) →
    w949381.w071004 n s k p z ρ u g τ γ

end w439130.E.w735106
