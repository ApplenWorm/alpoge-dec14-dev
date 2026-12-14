import P.M32130
import P.M37608

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace w439130.w494928
open w772194

variable {n : ℕ}

def w897134 (c : ℝ) (w : v506607 n → ℝ) (y : v506607 n) : Prop :=
  ∀ ψ : v506607 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → w214759 c ψ y

def w589159 (f : v506607 n → v506607 n) (y : v506607 n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (w984732 j)).det‖ ^ 2

def w924319 (ρ : v506607 n → ℝ) (τ : ℝ) (a w : v506607 n → ℝ) (y : v506607 n) : ℝ :=
  sInf ((fun σ => w314126 ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def v798554 (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def w463630 (Z : v748001 n) (W : v506607 n × ℂ → ℝ) : Prop := ∀ U t, Z.w166675 U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ w292380 (fun ξ => W (ξ, t ξ)) y v

def w656071 (Z : v748001 n) (μ : ℝ) (Q : Set (v506607 n) → Set (v506607 n) → (v506607 n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (v506607 n)) (t : Fin k → v506607 n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.w166675 (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def w126925 (Z : v748001 n) (w : v506607 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  w656071 Z μ fun U _ t c => w171915 U c fun ξ => w (ξ, t ξ)

def w420748 (Z : v748001 n) (W : v506607 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  w656071 Z μ fun _ K t c => ∀ y ∈ K, w214759 c (fun ξ => W (ξ, t ξ)) y

def w026080 (Z : v748001 n) (W : v506607 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  w656071 Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, w142498 (P *ᵥ v) ≤ w292380 (fun ξ => W (ξ, t ξ)) y v

def v754733 (Z : v748001 n) (a : ℕ) (W : v506607 n × ℂ → ℝ) {k : ℕ} (h : Fin k → v506607 n × ℂ → ℂ) : Prop :=
  (∀ i, Z.w149247 (h i) ∧ Z.w009495 a (fun p => W p + Real.log (1 + w142498 p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.w715738, ∑ i, c i * h i p = 0) → c = 0

def w338670 : Prop := ∀ (n : ℕ) (L : v506607 n →L[ℂ] v506607 n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (w984732 j)).det‖ ^ 2

def w749120 : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : v506607 n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def w129544 : Prop := ∀ (n : ℕ) (Z : v748001 n) (U V S : Set (v506607 n)) (t u : v506607 n → ℂ), Z.w166675 U t →
  Z.w166675 V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def w283302 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (w ρ : v506607 n → ℝ), IsOpen Ω → w668776 Ω w → w163219 ρ →
  ∀ (y : v506607 n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : v506607 n × ℝ => w314126 ρ p.2 w p.1) (y, s)

def w243228 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (w ρ : v506607 n → ℝ), IsOpen Ω → w735272 Ω w → w163219 ρ →
  ∀ (y : v506607 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ w292380 (fun p : v506607 n × ℂ => w314126 ρ ‖p.2‖ w p.1) (y, s) v

def w890212 : Prop := ∀ (n : ℕ) (Ω : Set (v506607 n)) (w ρ : v506607 n → ℝ) (c : ℝ), IsOpen Ω → w735272 Ω w → w163219 ρ →
  w171915 Ω c w → ∀ (y : v506607 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, w292380 (fun p : v506607 n × ℂ => w314126 ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def w391046 : Prop := ∀ (n : ℕ) (U : Set (v506607 n)) (a : v506607 n → ℝ) (G : v506607 n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    w292380 (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      w292380 (fun p : v506607 n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def w542736 : Prop := ∀ (n : ℕ) (Ω U : Set (v506607 n)) (w ρ a : v506607 n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  w735272 Ω w → w163219 ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, w292380 a y v ≤ 0) →
  ContDiffOn ℝ ∞ (w924319 ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ w292380 (w924319 ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → w924319 ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, w171915 Ω c w → w214759 (c / 2 ^ n) (w924319 ρ τ a w) y

def w453088 : Prop := ∀ (n N e b : ℕ) (Z : v748001 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : v506607 n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.w739387 ^ e) → Z.w398980 w →
  (∀ p ∈ Z.w715738, w p ≤ A + a * Real.log (1 + w142498 p.1) - b * Real.log (w142498 (Z.v455516 X e p))) → w126925 Z w μ →
  ∃ (W : v506607 n × ℂ → ℝ) (A' : ℝ), w463630 Z W ∧ w420748 Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.w715738, W p ≤ A' + (a + τ) * Real.log (1 + w142498 p.1) - b * Real.log (w142498 (Z.v455516 X e p))

def w103950 : Prop := ∀ (n : ℕ) (f : v506607 n → ℝ) (y : v506607 n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  w214759 c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, w142498 (P *ᵥ v) ≤ w292380 f z v

def v687446 : Prop := ∀ (n : ℕ) (Z : v748001 n) (W : v506607 n × ℂ → ℝ) (μ : ℝ), 0 < n → w463630 Z W → w420748 Z W μ →
  w026080 Z W (μ / 4)

def w703804 : Prop := ∀ (n : ℕ) (K : Set (v506607 n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → v506607 n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def w427944 : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (v798554 ε) ∧ (∀ x ≥ 0, v798554 ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (v506607 n)) (W : v506607 n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : v506607 n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * w142498 (P *ᵥ v) ≤ w292380 W ξ v) →
      w871701 U fun ξ => W ξ + N * v798554 ε (w142498 (P *ᵥ (ξ - y)))

def v830477 (Z : v748001 n) (W : v506607 n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (v506607 n)) (t : Fin k → v506607 n → ℂ)
    (y : Fin k → v506607 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.w166675 (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | w142498 (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * w142498 (P i *ᵥ v) ≤ w292380 (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def w421041 : Prop := ∀ (n k : ℕ) (Z : v748001 n) (W : v506607 n × ℂ → ℝ) (U : Fin k → Set (v506607 n))
  (t : Fin k → v506607 n → ℂ) (y : Fin k → v506607 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), w463630 Z W →
  v830477 Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.w398980 w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * v798554 ε (w142498 (P i *ᵥ (ξ - y i)))

def w038686 : Prop := ∀ (n : ℕ) (Z : v748001 n), ∃ a : ℕ, ∀ (U : Set (v506607 n)) (t : v506607 n → ℂ) (y₀ : v506607 n)
  (r : ℝ), Z.w166675 U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : v506607 n × ℂ → ℝ) (g : v506607 n → ℂ),
    Z.w398980 w → w553128 (ball y₀ r) g → ∃ h, Z.w149247 h ∧
      Z.w009495 a (fun p => w p + Real.log (1 + w142498 p.1)) h ∧ ∀ V u, Z.w166675 V u →
        v296260 V (fun ξ => Z.w938749 a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + w142498 ξ)) ≤
          C * v296260 (ball y₀ r) (fun ξ => w142498 fun j => w117638 g ξ (w984732 j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + w142498 ξ))

def w293232 : Prop := ∀ (n : ℕ) (Z : v748001 n), ∃ a : ℕ, ∀ (k : ℕ) (W : v506607 n × ℂ → ℝ)
  (U : Fin k → Set (v506607 n)) (t : Fin k → v506607 n → ℂ) (y : Fin k → v506607 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    w463630 Z W → v830477 Z W U t y P → ∃ h : Fin k → v506607 n × ℂ → ℂ, v754733 Z a W h

def w666384 : Prop := ∀ (n : ℕ) (Z : v748001 n) (W : v506607 n × ℂ → ℝ) (μ : ℝ), w463630 Z W → w026080 Z W μ →
  ∀ᶠ m : ℕ in atTop, w463630 Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (v506607 n))
    (t : Fin k → v506607 n → ℂ) (y : Fin k → v506607 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      v830477 Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def w193500 : Prop := ∀ (n N e b : ℕ) (Z : v748001 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : v506607 n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.w739387 ^ e) → Z.w398980 w →
  (∀ p ∈ Z.w715738, w p ≤ A + a * Real.log (1 + w142498 p.1) - b * Real.log (w142498 (Z.v455516 X e p))) → w126925 Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.w715738, ‖w021680 (S i) p‖ ^ 2 * w142498 (Z.v455516 X e p) ^ (b * m) ≤ B * (1 + w142498 p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def w021623 : Prop := ∀ (n : ℕ) (Z : v748001 n) (w : v506607 n × ℂ → ℝ) (η : v506607 n × ℂ → v506607 n) (Q : Set (v506607 n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.w715738 → (∀ j, Z.w149247 fun p => η p j) →
  (∀ U t, Z.w166675 U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    w897134 (κ * w589159 (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → w126925 Z w (κ * (volume Q).toReal / 4)

def w505039 : Prop := w823593 → w129544
def w833099 : Prop := w566298 → w010338 → w283302 → w243228
def w343989 : Prop := w566298 → w743135 → w187975 → w283302 → w890212
def w315927 : Prop := w566298 → w225407 → w283302 → w243228 → w890212 → w391046 → w542736
def w671048 : Prop := w566298 → w915377 → w743135 → w225407 → w823593 → w129544 → w542736 → w453088
def w149024 : Prop := w566298 → w923637 → w103950
def w817461 : Prop := w103950 → v687446
def w933543 : Prop := w338670 → w749120 → w703804
def w080525 : Prop := w566298 → w915377 → w427944
def w519344 : Prop := w129544 → w427944 → w421041
def w856336 : Prop := w566298 → w316825 → w743135 → w487251 → w823593 → w442664 → w038686
def w003660 : Prop := w316825 → w749120 → w421041 → w038686 → w293232
def w139349 : Prop := w703804 → w666384
def w688519 : Prop := v688080 → w069227 → w453088 → v687446 → w666384 → w293232 →
  w193500
def w154058 : Prop := w316825 → w823593 → w338670 → w021623

end w439130.w494928
