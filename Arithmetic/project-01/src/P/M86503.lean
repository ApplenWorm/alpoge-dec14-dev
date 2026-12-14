module
public import P.M73533
public import P.M08593
public import P.M67441

@[expose] public section

noncomputable section
namespace w439130.w385435
open Module MvPolynomial Filter Height Real
open w439130.V (v294081)
open w439130.V.w564828 (w946322 w440787 w188345)

abbrev w877358 : Type := Option Nat.Primes

def w733139 (y : w877358 → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def w836256 {r t : ℕ} (y : Fin t → w877358 → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  w440787 w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def w535604 {t : ℕ} (y : Fin t → w877358 → ℝ) (w : w877358) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, w440787 w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def v939668 {t : ℕ} (y : Fin t → w877358 → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : w877358 → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (w535604 y w (Λ (σ w)))
def w552174 {t : ℕ} (y : Fin t → w877358 → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ w836256 y B ≤ e
def v212767 : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → w877358 → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, w733139 (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → v939668 y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      w552174 y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure w816080 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : w946322 U J fun _ => ℚ

def w816080.v251885 (𝒮 : w816080) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def w816080.v843634 (𝒮 : w816080) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : w877358) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (w440787 w (𝒮.𝔸.val i (g a)))

def w987836 : Prop := ∀ (𝒮 : w816080) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : v294081 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : w877358 → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.v843634 g (V (σ w)) i w

structure System extends w816080 where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  w050415 : ∀ j x, tow816080.v251885 (P (j + 1)) x → tow816080.v251885 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, tow816080.v251885 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  w223354 : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  w891976 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev v954643 : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def w597018 (S : Set 𝒯.𝔸.L) (x : 𝒯.v954643) : Prop := (∀ j, 𝒯.tow816080.v251885 (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, w440787 (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def w266562 (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.v954643) : Prop := ∀ b, 𝒯.w597018 (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def v095923 (x : ℕ → 𝒯.v954643) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def v157218 (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.v954643) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def v406768 (Q : ∀ t : ℕ, (ℕ → Fin t → w877358 → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.w266562 S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → w877358 → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, w733139 (v i b) (C b * 𝒯.J i) ∧ w733139 (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.v157218 i Δ k x t)
        (fun i => 𝒯.v157218 i 1 (k + c) x t) ((k + 1) * ε)
end System

def v334149 : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.tow816080.v251885 (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.w597018 S x ∧ 𝒯.tow816080.v251885 P' x) ∧
  ∀ x, 𝒯.w597018 (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.w597018 S (c • lift 𝒯.f x)
def v056680 : Prop := ∀ 𝒯 : System, 𝒯.v406768 fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  v939668 (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def v970510 : Prop := ∀ 𝒯 : System, 𝒯.v406768 fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  w552174 (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def v722125 : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.w266562 S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.v665907 (𝒯.v095923 x s₁ * 𝒯.v095923 x s₂ / (𝒯.v095923 x s₃ * 𝒯.v095923 x s₄))

def w407979 : Prop := (w439130.V.v861628 fun _ => True) → w987836
def w572817 : Prop := v212767 → v056680 → v970510
def w008567 : Prop := v970510 → v722125
def w708268 : Prop := w188345 → v334149 → v722125 → w744398 1

end w439130.w385435
