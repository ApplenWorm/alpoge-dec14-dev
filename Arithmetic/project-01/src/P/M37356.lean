module
public import P.M93282
public import P.M36453
public import P.M13756

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [w089370 : Fintype θ]
  [w330885 : Fintype η]
  [w596585 : Fintype Φ]
  [w427552 : Fintype A]
  [w950310 : DecidableEq θ]
  [w958949 : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  w582376 : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  w945878 : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  w399424 : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  w720922 : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  w245440 : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.w089370 Cone.w330885 Cone.w596585 Cone.w427552 Cone.w950310 Cone.w958949

namespace Cone

variable (𝒞 : Cone)

def v668546 : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def w884527 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : w300491 p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def v768034 (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ x : Fin d → w300491 p (𝒞.θ ⊕ 𝒞.η) (w080701.w702044 p), (∀ j, 𝒞.w884527 (x j)) →
      ∃ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (w080701.w702044 p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.w884527 y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (w080701.w702044 p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (w080701.w702044 p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (w080701.w702044 p) _ (fun l => t ^ 𝒞.v668546 l * y l) (P f) =
              ev (w080701.w702044 p) _ y (P f)

def w060533 {g M : ℕ} (w693887 : 𝒞.θ ≃ w935068 g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => w667951 M τ (w693887 a)) value

def v907411 (g M : ℕ) : Prop :=
  𝒞.k₁ = w277345 g ∧
    ∃ (w693887 : 𝒞.θ ≃ w935068 g M) (w322887 : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.w060533 w693887 (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.w060533 w693887 (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.w060533 w693887 (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.w060533 w693887 (fun y => value y τ) τ) (𝒞.W f) = c * w593078 M τ (w322887 f)

end Cone

def w491654 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.v907411 g M ∧ 𝒞.v768034 g (g * w277345 g - 2) b

end w439130.w611278
