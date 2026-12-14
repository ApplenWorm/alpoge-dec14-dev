import P.M84950
import P.M88220
import P.M57341

section

noncomputable section
namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 MvPolynomial _root_.NumberField _root_.w351061 w439130.V.w618655
  w439130.V.w704960.w018697
open Fintype (card)

def w897821 {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |w578634 e v (ξ i)| ≤ |aeval e (ξ i)| ∧ w385166 M e v (ξ i)) → v = 0

def w754348 {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def w286443 (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def w962745 : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, w897821 ξ c M (e j)) →
  (∀ j, w754348 ξ η (e (some j)) (e none)) → ∃ w300727 : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ w056122 (w286443 k ξ) (fun l => e l.1 l.2) M ρ w300727

def w210181 : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, v992012 c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        w754348 ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def w706749 : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, v992012 (2 ^ a) (ξ i)) →
  c ≤ w719260 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ w836093 (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, w897821 ξ c M fun l => e j l) →
  (∀ j, w754348 ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    w598595 m (w836093 (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def w798437 : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, v992012 (2 ^ a) (ξ i)) → c ≤ w719260 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (w719260 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ w897821 ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def w633673 (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def w768802 {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), w733139 w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (w578634 (v716576 z) (w117464 z β) (ξ i)) ≤
      Λ * w (aeval (v716576 z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * w578634 z β x) ≤ Λ

def w613172 {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → w768802 B ξ (∑ a, C (lam a) * X a)

def w534509 : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  v992012 ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, v992012 (w719260 2 ((g + 2) ^ 4)) (ξ i)) ∧
        w768802 (w719260 2 ((g + 2) ^ 2)) ξ x

def w159940 : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, v992012 (w719260 2 ((g + 3) ^ 4)) (ξ i)) ∧ w613172 (w719260 2 ((g + 3) ^ 2)) g ξ

def w377754 : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      w613172 B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → w290609.w795069 m (τ (z a)) →
      (v716576 z = fun i => (e i : F)) →
  ((w117464 z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, w385166 (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def w280640 : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      w613172 B (n + 1) ξ → w290609.v379691 m π z →
  (minpoly ℚ (z 0)).natDegree = d → w897821 ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def w193093 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (w719260 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, w290609.v379691 m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def w469087 : Prop := w702762.w077639 fun g => w719260 6 (7 * (g + 4) ^ 4)

def w367739 : Prop := w179356.w932337 fun g => w719260 6 ((g + 2) ^ 27)

def w013971 : Prop := w450958 → w533256 → w962745 → w706749
def w356026 : Prop := w456938 → w210181 → w706749 → w798437
def w541759 : Prop := w450958 → w428606 → w036196 fun g => w633673 (2 * g + 1)
def w495077 : Prop := w450958 → w030591 → w365567 → v692762 → w569149 →
  (w036196 fun g => w633673 (2 * g + 1)) → w534509
def w520924 : Prop := w450958 → w534509 → w159940
def w781464 : Prop := w322274.v879065.w735649 → w290609.w709521 →
    w408749 → w958969 →
    w377754
def w360650 : Prop := w408749 → w670042 → w572647 → w377754 →
    w280640
def w443166 : Prop :=
  w813330 → w159940 → w280640 → w798437 → w193093
def w692081 : Prop := w290609.w133421 → w361134 →
    w193093 →
    w469087
def w919207 : Prop := w469087 → w367739

structure w997902 : Prop where
  w727006 : w450958
  w473136 : w322274.v786994.w416564
  w683356 : w322274.v879065.w735649
  radical : w290609.w709521
  discriminant : w290609.w133421
  generated : w361134
  w387973 : w813330
  short : w132979
  roots : w018697.w836271
  mono : w820376.w552837.w096169

structure w836271 : Prop where
  cut : w813508
  w215121 : w638307
  w464261 : w596160
  height : w644841
  step : w615495
  frames : w845110
  w152134 : w765833
  avoid : w456938
  w901029 : w962745
  cells : w210181
  cluster : w013971
  count : w356026
  w407061 : w541759
  speed : w495077
  linear : w520924
  integral : w781464
  w199536 : w360650
  minimal : w443166
  core : w692081
  all : w919207

theorem w020073 (k : w997902) (s : w836271) (w208618 : w820376.w552837.w885023) :
    w367739 :=
  have w152134 := s.w152134 k.w727006 k.short
      (s.frames s.cut (s.step s.w215121 (s.w464261 k.w473136) k.mono s.height w208618))
  have linear := s.linear k.w727006 (s.speed k.w727006 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.w407061 k.w727006 (k.roots.roots k.w727006)))
  s.all (s.core k.discriminant k.generated (s.minimal k.w387973 linear
    (s.w199536 k.roots.w050328 k.roots.w117464 k.roots.split
    (s.integral k.w683356 k.radical k.roots.w050328 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.w727006 w152134 s.w901029))))

end w403962.w179356.v298554
