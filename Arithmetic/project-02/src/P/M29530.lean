import P.M46164

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w579027)
open w439130.w000119.w851393 (w293803 v224228 w724118)

def w094525 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (I : v174850 (w158898 2 (m + 1))) (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m)))
    (N : ℕ), P ∈ w579027 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * v957260 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (U.coeff j).vars) →
    ∃ R : v129527 K (w049505 r m),
      ev K (w158898 2 (m + 1)) ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] (D p K I P) =
        w569591 p K r m y ^ N * R

def w662309 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) (N : ℕ) (Q R : v129527 K (w049505 r m))
    (ω : w667447 r → ℝ) (γ : ℝ), Q = w569591 p K r m y ^ N * R → Q ∈ w271546 p (w049505 r m) K ω γ →
    R ∈ w271546 p (w049505 r m) K ω (γ - N * ω y)

def w641451 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → w667447 r) (N : Fin n → ℕ)
    (Q : v129527 K (w049505 r m)), Function.Injective y → (∀ j, ∃ R, Q = w569591 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, w569591 p K r m (y j) ^ N j) * R

def w453764 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : v129527 K (w158898 2 (m + 1))) (x : w300491 p (Fin 2) (v129527 K (w049505 r m)))
    (w : WittVector p (v129527 K (w049505 r m))) (D' Λ Γ : ℝ),
    P ∈ w271546 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w]) P -
        w293803 p K m P x ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ) * D')

def w787366 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (v129527 K (w049505 r m))),
    WittVector.truncate (m + 1) (w207692 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          w317477 p (w049505 r m) K w667447.v198511) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            w317477 p (w049505 r m) K w667447.w136368) +
          w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def w068351 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (v129527 K (w049505 r m))) (P : v129527 K (w158898 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (w207692 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * w479220 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368) + Y * w).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (w454515 p K r m) P -
        ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          w293803 p K m P
            ![WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                w317477 p (w049505 r m) K w667447.w136368,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                w317477 p (w049505 r m) K w667447.w136368) + Y * w]
            ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def w089098 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m)))
    (E' : w300491 p (Fin 2) (v129527 K (w049505 r m))) (N : ℕ), P ∈ w579027 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (U.coeff j).vars) →
    ∃ R, w293803 p K m P ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] E' = w569591 p K r m y ^ N * R

def w633485 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    w199037 p (w049505 r m) K (map (v224228 p K m) (ρ j)) ∈ w635708 p K r m k ρ

end w439130.w906888.w042895.w851393
