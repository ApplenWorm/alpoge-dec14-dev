module
public import P.M03981

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial

def v897773.w016848 {ι : Type} [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def w299498 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def w907766 (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s : ℕ), V.w818372 →
    V.w016848 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def w646059 : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    w907766 T C p₀

def w893602 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    w299498 ρ s →
    ∃ (V : Fin (m s) → v897773 ι), (∀ t, (V t).w818372 ∧ (V t).w016848 (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def w026433 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ w893602 m s'

def w392963 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : v897773 ι) (s k : ℕ), V.w818372 →
    V.w016848 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : v129527 (w080701.w702044 p) (fun _ : ι => 2), A ∈ w271546 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p ι S), V.w884527 x →
        ev (w080701.w702044 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ w271546 p _ _ 1 (k₁ s k)) ∧
        V.w647281 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j

def w935523 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    w392963 T k₁ p₀

def w194907 : Prop := w646059 → w935523

end w439130.w611278
