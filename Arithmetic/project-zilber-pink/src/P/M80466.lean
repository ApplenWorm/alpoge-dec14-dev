module
public import P.M06749

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

def w108579 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [CommRing K] (a b c : K),
    v978183 p a b = v978183 p b a ∧
      v978183 p a b + v978183 p (a + b) c = v978183 p b c + v978183 p a (b + c) ∧
      v978183 p (c * a) (c * b) = c ^ p * v978183 p a b

def w977795 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (a b : K),
    D (v978183 p a b) = (a + b) ^ (p - 1) * D (a + b) - a ^ (p - 1) * D a - b ^ (p - 1) * D b

def w024410 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ε : K),
    ∃ (V : Type) (_ : CommRing V) (first : V →+* K) (second : V → K),
      w221475 p first ε second ∧ Function.Bijective fun v => (first v, second v)

def w049880 : Prop := w108579 → w024410

def w925734 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] [Algebra.FormallySmooth B A] (π : A →+* K) (ε : K) (δ : B → K),
    w221475 p (π.comp (algebraMap B A)) ε δ →
      ∃ δ' : A → K, w221475 p π ε δ' ∧ ∀ b, δ' (algebraMap B A b) = δ b

def w213582 : Prop := w024410 → w925734

def w538460 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] (π : A →+* K) (h : A → K), w221475 p π 0 h → (∀ b, h (algebraMap B A b) = 0) →
      ∃ Λ : Ω[A⁄B] →+ K, (∀ a ω, Λ (a • ω) = π a ^ p * Λ ω) ∧
        ∀ a, Λ (KaehlerDifferential.D B A a) = h a

def w658616 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K), ∃ E : Derivation R K K, ∀ z, E z = D^[p] z

def w236795 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K) (v : K),
    D^[p - 1] (v ^ (p - 1) * D v) = v ^ (p - 1) * D^[p] v - D v ^ p

def w590003 : Prop :=
  ∀ (R S κ η : Type) [CommRing R] [IsDomain R] [CommRing S] [Fintype κ] [DecidableEq κ]
    (x : R →+* S) (v : η → κ → R) (j : η ↪ κ) (M : Matrix κ κ S),
    ¬ LinearIndependent R v → (∀ e i, M i (j e) = x (v e i)) → M.det = 0

def w645806 : Prop :=
  ∀ (S κ L : Type) [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S),
    LinearIndependent S v → ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0

def w545823 : Prop :=
  ∀ (R σ : Type) [CommRing R] (g r : ℕ)
    (M : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) (MvPolynomial σ R)),
    (∀ i a, (M i (.inl a)).totalDegree ≤ 1) → (∀ i b, (M i (.inr b)).totalDegree = 0) →
      M.det.totalDegree ≤ g

def w940438 : Prop :=
  ∀ (k T : Type) [Field k] [CommRing T] [Algebra k T] (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜]
    (U : Set kˣ) (c : T) (e : ℤ), U.Infinite →
    (∀ t ∈ U, ∃ σ : T →ₐ[k] T, (∀ d, ∀ a ∈ 𝒜 d, σ a = (t : k) ^ d • a) ∧ σ c = (t : k) ^ e • c) →
      c = 0 ∨ ∃ d : ℕ, (d : ℤ) = e ∧ c ∈ 𝒜 d

def w678669 : Prop :=
  ∀ (k T σ : Type) [Field k] [CommRing T] [IsDomain T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T) (U : Set k), U.Infinite →
    (∀ z ∈ U, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def w086711 : Prop :=
  ∀ (k Λ D : Type) [Field k] [Infinite k] [Fintype Λ] [Finite D] (S : D → Type)
    [∀ j, Field (S j)] [∀ j, Algebra k (S j)] (v : ∀ j, Λ → S j), (∀ j, v j ≠ 0) →
      ∃ c : Λ → k, ∀ j, ∑ l, c l • v j l ≠ 0

def w592181 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p],
    w221475 p (WittVector.constantCoeff : WittVector p K →+* K) 1 fun w => w.coeff 1

end w439130.w611278.v160468
