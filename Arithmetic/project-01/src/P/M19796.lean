module
public import P.M74175

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

structure v897773 (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  w245440 : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace v897773

variable {ι : Type} [DecidableEq ι] (V : v897773 ι)

def w884527 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : w300491 p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def v064536 (p : ℕ) [Fact p.Prime] : w300491 p V.dependent (v129527 (w080701.w702044 p) fun _ : ι => 2) :=
  fun i => aeval (w317477 p (fun _ : ι => 2) (w080701.w702044 p)) (V.eqn i)

def w647281 (p : ℕ) [Fact p.Prime] : v129527 (w080701.w702044 p) fun _ : ι => 2 :=
  w199037 p (fun _ : ι => 2) (w080701.w702044 p) (map (Int.castRingHom (w080701.w702044 p)) V.Δ)

end v897773

def w207120 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def w180181 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : v129527 (w080701.w702044 p) (fun _ : ι => 2),
      A ∈ w271546 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
        ev (w080701.w702044 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ w271546 p _ _ 1 k₁) ∧
        V.w647281 p ^ T * A = ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j

def w485926 : Prop := w207120 → w180181

def w251658 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : v129527 (w080701.w702044 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2)),
        P ∈ w271546 p _ _ 1 k → R ∈ w271546 p _ _ 1 k → P ∈ w271546 p _ _ τ γ → (∀ i j, B i j ∈ w271546 p _ _ 1 k₁) →
        V.w647281 p ^ T * (P - w199037 p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P ≠ 0 →
        ∃ P' ∈ null p (w080701.w702044 p) 2 k' (V.v064536 p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) 1,
          ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P' ≠ 0

def w346606 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, v023688 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → v023688 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : v129527 (w080701.w702044 p) (fun _ : ι => 2),
          P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧ P ∈ w271546 p _ _ τ γ ∧
          ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
            ev (w080701.w702044 p) _ x P = ev (w080701.w702044 p) _ x (w199037 p _ _ (X u) * R)) →
      v023688 (z u) ≤ (γ + η) * J

def w752203 : Prop :=
  w439130.w966260.Core.w166550 → w180181 → w251658 → w346606

end w439130.w611278
