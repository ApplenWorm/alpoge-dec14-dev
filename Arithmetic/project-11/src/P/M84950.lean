import P.M83433
import P.M33178

section

noncomputable section
namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 MvPolynomial Height _root_.w351061 w439130.V.w618655
open Fintype (card)

def w427015 {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := w289413 (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => w578634 y (v a) (ξ i) / aeval y (ξ i)) V

def w598595 (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ w759676.w739731 X E t

def w056122 {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (w300727 : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ w300727 v = w300727 v' ∧ ∀ i, w385166 M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |w578634 y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |w578634 y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def w813508 : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → w991101 T ρ y → H ≠ 0 → H.vars ⊆ T →
      w759676.v721114 X b H →
  aeval y H = 0 → w759676.w739731 X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, w759676.v721114 X ((b + 1) ^ 2) R ∧ w991101 (T.erase j) (Function.update ρ j R) y

def w638307 : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, w759676.v721114 X b (ρ i)) →
  w991101 (Finset.univ.map e) ρ y → (∀ i, v992012 c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, w759676.v721114 X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (w820376.w057328.v882934 ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          w820376.w552837.v864413 ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = w578634 y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, v992012 (c + 2) P ∧ x l = aeval y P

def w978806 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ w289413 f (fun i a => V a i / f i) W) →
      w820376.w552837.w360535 f V (W - s ^ 2)

def w644841 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), v992012 c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def w456168 (A L : ℕ) : ℕ := w820376.w552837.w289288 (2 ^ (4 * A + 4)) 1 (L + 2)

def w497546 : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, w759676.v721114 X (2 ^ 2 ^ L) (ρ i)) → w991101 (Finset.univ.map e) ρ y →
      (∀ i, v992012 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ w456168 A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ w427015 ξ y v (2 * J)) ∨
        w759676.w764877 (2 ^ 2 ^ w456168 A L) m J (y ∘ e)

def w836093 (A : ℕ) : ℕ := w719260 3 (100 * (A + 1) ^ 2)

def w434520 : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, v992012 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ w836093 A : ℕ) ≤ J →
    w598595 m (w836093 A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ w427015 ξ y v (2 * J)

def w533256 : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (w300727 : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, v992012 (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ w836093 (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        w598595 m (w836093 (3 * A + 2)) J (y ∘ t) ∨ w056122 ξ y M ((A + 1) * ρ) w300727

def w456938 : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ w598595 (4 * a * (E + 2) ^ (k + 1)) E J t

def w596160 : Prop := w322274.v786994.w416564 → w978806
def w615495 : Prop := w638307 → w978806 → w820376.w552837.w096169 → w644841
    → w820376.w552837.w885023 → w497546
def w845110 : Prop := w813508 → w497546 → w434520
def w765833 : Prop := w450958 → w132979 → w434520 → w533256

end w403962.w179356.v298554
