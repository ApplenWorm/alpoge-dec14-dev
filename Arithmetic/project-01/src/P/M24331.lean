module
public import P.M24149
public import P.M44104
public import P.M98778

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

def w638799 (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (N k T k₁ : ℕ),
    V.w016848 N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : v129527 (w080701.w702044 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2)),
        P ∈ w271546 p _ _ 1 k → R ∈ w271546 p _ _ 1 k → P ∈ w271546 p _ _ τ γ → (∀ i j, B i j ∈ w271546 p _ _ 1 k₁) →
        V.w647281 p ^ T * (P - w199037 p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P ≠ 0 →
        ∃ P' ∈ null p (w080701.w702044 p) 2 (k' N a) (V.v064536 p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) 1,
          ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P' ≠ 0

def w493833 : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    w638799 C₀ p₀ k'

def w267998 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (N k n : ℕ), V.v967289 →
    V.w016848 N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → v023688 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : v129527 (w080701.w702044 p) (fun _ : ι => 2),
          P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧ P ∈ w271546 p _ _ τ γ ∧
          ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
            ev (w080701.w702044 p) _ x P = ev (w080701.w702044 p) _ x (w199037 p _ _ (X u) * R)) →
      v023688 (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def w638079 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ w267998 J₀

def w410269 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → w109773 B → w698843 → w493833 →
    w638079

end w439130.w611278
