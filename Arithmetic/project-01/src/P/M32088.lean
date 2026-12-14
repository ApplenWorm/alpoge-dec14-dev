module
public import P.M98793
public import P.M06749
public import P.M90199

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

structure w303889 (𝒞 : Cone) (g : ℕ) where
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  D : (Fin g → E) → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  R : 𝒞.θ → E → E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  U : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ

attribute [instance] w303889.fintype w303889.decEq

def w913095 {σ F : Type} [Field F] [NumberField F] (ψ : MvPolynomial σ F) : ℝ :=
  logHeight fun m : ψ.support => ψ.coeff m

def v939668 {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} (H : E → Fin g → F) (D : ℕ) (A : ℝ) : Prop :=
  ∀ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 → Ψ.IsHomogeneous D → A ≤ w913095
    (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ : MvPolynomial (Fin (4 * g ^ 4) × E) F)

def w290733 {θ τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] (y : θ → F) (v : τ → θ → F) (I : Option τ → θ) : F :=
  (Matrix.of fun s t : Option τ => s.elim y v (I t)).det

def w368697 {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) (row : Fin k → E) : F :=
  (Matrix.of fun i j => N (row i) (col j)).det

def w477103 (p : ℕ) {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S)
    (δ : MvPolynomial ι ℤ → S) : Prop :=
  v160468.w221475 p (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom 1 δ ∧ ∀ G ∈ I, δ G = 0

namespace w303889
variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {S : Type} [CommRing S]

def v606273 (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop := (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit (aeval x (𝓗.U α))

variable (𝒞) in
def v864413 (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop := ∀ G ∈ 𝒞.I, ∑ l, v l * aeval x (pderiv l G) = 0

def v137121 (x : 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ) (v : 𝒞.θ ⊕ 𝒞.η → S) (e e' : 𝓗.E) : S :=
  ∑ c, aeval x (𝓗.R a e e' c) * v (.inl c)

def v412643 (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ : Fin g → 𝓗.E) (e : 𝓗.E) (j : Fin g) : S :=
  aeval x (𝓗.D (Function.update E₀ j e))

structure v686540 (s : ℕ) : Prop where
  w849280 : card (𝒞.θ ⊕ 𝒞.η) + card 𝒞.Φ + card 𝓗.E + g + 𝒞.k₁ ≤ s
  w382262 : (∀ f, v992012 s (𝒞.W f)) ∧ (∀ E, v992012 s (𝓗.D E)) ∧ (∀ a e e' c, v992012 s (𝓗.R a e e' c)) ∧
    ∀ α, v992012 s (𝓗.U α)
  generated : w364882.w730643 s 𝒞.I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ w596923 s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I

def v602443 : Prop := ∀ (F : Type) [Field F] [CharZero F] (x : 𝒞.θ ⊕ 𝒞.η → F), 𝓗.v606273 x →
  (∀ E₀ E, aeval x (𝓗.D E₀) ^ g * aeval x (𝓗.D E) =
    aeval x (𝓗.D E₀) * (Matrix.of fun i j => 𝓗.v412643 x E₀ (E i) j).det) ∧
  (∀ E₀ i j, i ≠ j → 𝓗.v412643 x E₀ (E₀ i) j = 0) ∧ (∀ a e e', 𝓗.v137121 x a x e e' = 0) ∧
  ∀ v, v864413 𝒞 x v → ∀ a e e', 𝓗.v137121 x a v e e' = 𝓗.v137121 x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.v137121 x a v e e' = x (.inl a) ^ 2 * 𝓗.v137121 x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.v137121 x a v e e' = ∑ j, 𝓗.v412643 x E₀ e j * 𝓗.v137121 x a v (E₀ j) e'

structure w109972 (k : Type) [Field k] where
  Label : Type
  const : Label → 𝒞.Φ → 𝓗.E → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k
  lin : Label → 𝒞.Φ → 𝓗.E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k

variable {𝓗} {k : Type} [Field k] (P : 𝓗.w109972 k) [Algebra k S]

def w109972.v080867 (x : 𝒞.θ ⊕ 𝒞.η → S) (ξ : 𝒞.θ → S) (l : P.Label) (f : 𝒞.Φ) (e : 𝓗.E) : S :=
  aeval x (P.const l f e) + ∑ c, aeval x (P.lin l f e c) * ξ c

structure w109972.w431858 (p : ℕ) (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop where
  euler : ∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0
  cross : ∀ δ, w477103 p 𝒞.I x δ → ∀ l f f' e, aeval x (𝒞.W f') ^ p * P.v080867 x (fun c => δ (X (.inl c))) l f e =
    aeval x (𝒞.W f) ^ p * P.v080867 x (fun c => δ (X (.inl c))) l f' e
  cramer : ∀ ξ l f e E₀, aeval x (𝓗.D E₀) ^ p * P.v080867 x ξ l f e =
    ∑ j, 𝓗.v412643 x E₀ e j ^ p * P.v080867 x ξ l f (E₀ j)
  flat : ∀ v, v864413 𝒞 x v → ∀ a f E₀, IsUnit (x (.inl a) * aeval x (𝒞.W f * 𝓗.D E₀)) → ∀ z : 𝓗.E → S,
    (∀ e', ∑ e, z e * 𝓗.v137121 x a v e e' = 0) → ∀ l, ∑ e, ∑ c, z e ^ p * aeval x (P.lin l f e c) * v (.inl c) ^ p = 0

variable (𝓗)

def w636955 (b p₀ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∃ P : 𝓗.w109972 (w357961.w080701.w702044 p),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.v668546 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.v668546 (p * 𝒞.k₁ + b)) ∧
  (∀ (S : Type) [CommRing S] [Algebra (w357961.w080701.w702044 p) S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.v606273 x → P.w431858 p x) ∧
  ∀ x : 𝒞.θ ⊕ 𝒞.η → w357961.w080701.w702044 p, 𝓗.v606273 x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
    LinearIndependent (w357961.w080701.w702044 p) fun j l => P.v080867 x ξ l f (E₀ j)

structure w767388 (N s : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) : Prop where
  degree : finrank ℚ L' ≤ s
  base : ∀ a, x (.inl a) = algebraMap L L' (y a)
  one : y a₀ = 1
  isOpen : 𝓗.v606273 x
  ne_zero : aeval x (𝓗.D E₀) ≠ 0 ∧ ∃ f, aeval x (𝒞.W f) ≠ 0
  injective : ∀ v, v864413 𝒞 x v → v (.inl a₀) = 0 → (∀ e e', 𝓗.v137121 x a₀ v e e' = 0) → ∀ c, v (.inl c) = 0
  frames : (𝒞.k₁ - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤ logHeight (fun f => aeval x (𝒞.W f)) + s * finrank ℚ L'
  w643439 : (g + 2 - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    logHeight (fun E => aeval x (𝓗.D E)) + s * finrank ℚ L'
  positive : ∀ D ≤ 2 * g ^ 3,
    v939668 (𝓗.v412643 x E₀) D ((D - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) - s * finrank ℚ L')
  w686491 : logHeight (fun q : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)) ≤
    3 * logHeight (x ∘ .inl) + s * finrank ℚ L'
  discriminant : Real.log |(discr L' : ℝ)| ≤ s * (Real.log |(discr L : ℝ)| + logHeight y + 1)

end w303889
end w439130.w611278.w960669
