import P.M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

variable {n : ℕ}

def w021680 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : v506607 n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure v748001 (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  w739387 : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  w176771 : w739387 ≠ 0
  w096180 : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C w739387

namespace v748001
variable (Z : v748001 n)

def w715738 : Set (v506607 n × ℂ) := {p | w021680 Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.w739387 ≠ 0}

def w166675 (U : Set (v506607 n)) (t : v506607 n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.w715738

def w149247 (h : v506607 n × ℂ → ℂ) : Prop := ∀ U t, Z.w166675 U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def w938749 (a : ℕ) (ξ : v506607 n) : ℝ := (‖MvPolynomial.eval ξ Z.w739387‖ / (2 + w142498 ξ) ^ a) ^ a

def w398980 (w : v506607 n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.w166675 U t → w668776 U (fun ξ => w (ξ, t ξ)) ∧ w871701 U fun ξ => w (ξ, t ξ)

def w815218 (w : v506607 n × ℂ → ℝ) : Prop := ∀ U t, Z.w166675 U t → w668776 U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, w171915 (ball y r) c fun ξ => w (ξ, t ξ)

def w009495 (a : ℕ) (w : v506607 n × ℂ → ℝ) (h : v506607 n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.w166675 U t →
  v296260 U (fun ξ => Z.w938749 a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def v455516 {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : v506607 n × ℂ) : ι → ℂ :=
  fun i => w021680 (S i) p / MvPolynomial.eval p.1 Z.w739387 ^ e

end v748001

def w823593 : Prop := ∀ (n N e : ℕ) (Z : v748001 n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.w715738.Nonempty ∧ (∀ p ∈ Z.w715738, ∀ U t, Z.w166675 U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.w715738] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.w715738, Z.w938749 a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + w142498 p.1) ^ a ∧ ∃ t, Z.w166675 (ball p.1 (Z.w938749 a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.w938749 a p.1), ‖MvPolynomial.eval p.1 Z.w739387‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.w739387‖ ∧
      ‖Z.v455516 S e (ξ, t ξ) - Z.v455516 S e p‖ ≤ 1 / 2

def w442664 : Prop := ∀ (n : ℕ) (Z : v748001 n), ∃ (Ω : Set (v506607 (n + 1))) (root : v506607 (n + 1) → ℂ) (a : ℕ),
  w737356 Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.w715738 ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.w715738, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.w938749 a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def w941788 : Prop := ∀ (n : ℕ) (Z : v748001 n), ∃ a : ℕ, ∀ (U : Set (v506607 n)) (t : v506607 n → ℂ) (y₀ : v506607 n)
  (r : ℝ), Z.w166675 U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : v506607 n × ℂ → ℝ) (l : ℝ) (g : v506607 n → ℂ),
    Z.w398980 w → 0 < l → w553128 (ball y₀ r) g → ∃ h, Z.w149247 h ∧
      Z.w009495 a (fun p => w p + l * Real.log (1 + w142498 p.1)) h ∧
      ENNReal.ofReal l * v296260 (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + w142498 ξ)) ≤
        C * v296260 (ball y₀ r) (fun ξ => w142498 fun j => w117638 g ξ (w984732 j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + w142498 ξ))

def w069227 : Prop := ∀ (n : ℕ) (Z : v748001 n), ∃ e : ℕ, ∀ h, Z.w149247 h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.w715738, ‖h p‖ ≤ B * (1 + w142498 p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.w715738, w021680 S p = MvPolynomial.eval p.1 Z.w739387 ^ e * h p

def w218579 : Prop := ∀ (n : ℕ) (Z : v748001 n) (w : v506607 n × ℂ → ℝ), 0 < n → Z.w815218 w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → v506607 n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.w149247 (h i) ∧ Z.w009495 a (fun p => m * w p + τ * m * Real.log (1 + w142498 p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.w715738, ∑ i, c i * h i p = 0) → c = 0

def v688080 : Prop := ∀ (n N e a : ℕ) (Z : v748001 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.w739387 ^ e) → ∃ E E' : ℕ, ∀ (h : v506607 n × ℂ → ℂ) (w : v506607 n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.w149247 h → Z.w009495 a w h →
    (∀ p ∈ Z.w715738, w p ≤ A + j * Real.log (1 + w142498 p.1) - i * Real.log (w142498 (Z.v455516 X e p))) → ∃ B : ℝ, ∀ p ∈ Z.w715738,
      ‖MvPolynomial.eval p.1 Z.w739387 ^ E * h p‖ ^ 2 * w142498 (Z.v455516 X e p) ^ i ≤ B * (1 + w142498 p.1) ^ (j + E')

def w553140 : Prop := ∀ (n N e b : ℕ) (Z : v748001 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : v506607 n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.w739387 ^ e) → Z.w815218 w →
  (∀ p ∈ Z.w715738, w p ≤ A + a * Real.log (1 + w142498 p.1) - b * Real.log (w142498 (Z.v455516 X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.w715738,
        ‖w021680 (S i) p‖ ^ 2 * w142498 (Z.v455516 X e p) ^ (b * m) ≤ B * (1 + w142498 p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end w439130.w772194
