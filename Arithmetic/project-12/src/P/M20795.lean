import P.M44674

noncomputable section
namespace w439130.w242815
open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554

section w738162
variable {R : Type} [CommRing R]

def w324735 (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)

def w016495 (u : Fin 4 → R) : R := w324735 ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)

def v137121 (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ

def w978455 (u : Fin 4 → R) : Prop := ∃ j, w016495 (u ∘ v137121 j) = 0

variable (R) in
def w686491 : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}

def v477196 (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]

end w738162

def w446596 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ w016495 u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ w686491 K, u = c • v477196 P

def v405209 : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ w686491 K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, v477196 P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F

def w603879 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (w016495 ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ w016495 (u ∘ v137121 j) = 0}

def v359527 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)

def v605873 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, v774258 a → v359527 S a → w978455 a ∨
    logHeight a ≤ ack 13 28 * v655071 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def w944804 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ v774258 a ∧ v359527 S a}.Infinite ↔ (w686491 F).Infinite)

def w711115 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite

def w493557 {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (v655071 fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def w356692 : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → w493557 29 N c x

section w897473
variable (k : Type) [Field k]

def w345138 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)

def v439092 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}

def w063157 (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  w030724 k L ∧ w236986 k L ≤ 1 ∧ w345138 k a ∧ ∑ i, a i ^ N = 0 ∧ C = v439092 k a}

variable {k} in
def w124057 {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3

variable {k} in
def w479730 {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)

def v094498 (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | w124057 ζ η (x ∘ v137121 j)}}

def w018971 : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | w479730 δ β γ (x ∘ v137121 j)}}

end w897473

def w691468 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  w063157 k N = if N = 8 then v094498 k N ∪ w018971 k else v094498 k N

def w624524 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (v094498 k N).ncard = 3 * N ^ 2) ∧ (w018971 k).ncard = 384 ∧ Disjoint (v094498 k 8) (w018971 k)

end w439130.w242815
