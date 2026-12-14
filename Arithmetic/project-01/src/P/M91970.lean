import P.M18148
import P.M44265

noncomputable section

open MvPolynomial Metric Filter Topology w439130 w439130.V.w052580 w439130.w772194

namespace w675311

def w470576 : Prop := ∀ (p : ℕ) (w ψ : v506607 p → ℝ) (y v : v506607 p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  w341306.v788731 (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ w292380 ψ y v

def v798554 {n : ℕ} (l : ℝ) (y : v506607 n) (q : v506607 n × ℂ) : ℝ := l * Real.log (1 + w142498 (q.1 - y))

open Classical in
def w100376 : Prop := ∀ (n : ℕ) (Z : v748001 n), ∃ a : ℕ, ∀ (U : Set (v506607 n)) (t : v506607 n → ℂ) (y : v506607 n) (r : ℝ),
  Z.w166675 U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : v506607 n × ℂ → ℝ) (l : ℝ) (g : v506607 n → ℂ),
    Z.w398980 w → 1 ≤ l → w553128 (ball y r) g → ∃ h, Z.w149247 h ∧ ∀ U' t', Z.w166675 U' t' →
      v296260 U' (fun ξ => Z.w938749 a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + v798554 l y (ξ, t' ξ)) ≤
        C * v296260 (ball y r) (fun ξ => w142498 fun j => w117638 g ξ (w984732 j)) fun ξ => w (ξ, t ξ) + v798554 l y (ξ, t ξ)

def w668408 {n : ℕ} (Z : v748001 n) (W : v506607 n × ℂ → ℝ) : Prop := (∀ q ∈ Z.w715738, 0 ≤ W q) ∧ (∃ q ∈ Z.w715738, 0 < W q) ∧
  (∀ U t, Z.w166675 U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.w398980 fun q => Real.log (max (W q) ε)

def w958712 : Prop := ∀ (n : ℕ) (Z : v748001 n) (h : ℕ → v506607 n × ℂ → ℂ), (∀ i, Z.w149247 (h i)) →
  (∀ U t, Z.w166675 U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, v296260 (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : v506607 n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.w149247 f ∧
      ∀ q ∈ Z.w715738, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def w438001 : Prop := ∀ (n m : ℕ) (Z : v748001 n) (W : v506607 n × ℂ → ℝ), w668408 Z W → ∃ (a l : ℕ) (h : v506607 n × ℂ → ℂ)
  (B : NNReal), Z.w149247 h ∧ (∃ q ∈ Z.w715738, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.w166675 U t →
    v296260 U (fun ξ => Z.w938749 a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + w142498 ξ)) ≤ B

def w397796 : Prop := ∀ (n c : ℕ) (Z : v748001 n) (W : v506607 n × ℂ → ℝ) (π : v506607 n × ℂ → ℂ) (B : ℝ), w668408 Z W →
  (∀ U t, Z.w166675 U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.w715738, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.w739387‖ ^ c ≤ B * (1 + w142498 q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.w715738, w021680 S q ≠ 0) ∧ (∀ q ∈ Z.w715738, W q = 0 → w021680 S q = 0) ∧
      (Z.w149247 π → (∀ q ∈ Z.w715738, 0 < W q) → ∃ S', ∀ q ∈ Z.w715738, w021680 S' q = w021680 S q * π q)

def w009306 : Prop := w262510 fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : v748001 p)
  (ev : v506607 p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.w715738, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.w739387‖ ≤ B * (1 + w142498 q.1) ^ c) ∧
    (∀ U t, Z.w166675 U t → w166675 τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.w715738, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.w715738, ev q f = ev q g * w021680 S q) ∧ (f = 0 → ∀ q ∈ Z.w715738, w021680 S q = 0)

structure w705132 : Prop extends w341306.w403962 where
  w951385 : w743135
  w667795 : w187975
  w234242 : w487251
  w005637 : w442664
  pointwise : v688080
  w384619 : w069227
  w130779 : w341306.w521420

structure w903279 : Prop where
  resolve : w705132 → w412276
  w759409 : w705132 → w341306.w752521 → w329409
  w644739 : w705132 → w470576
  w795205 : w705132 → w418408 → w470576 → w568716
  w111835 : w705132 → w100376
  w793606 : w705132 → w958712
  w531101 : w705132 → w100376 → w958712 → w438001
  w074966 : w705132 → w438001 → w397796
  w627659 : w705132 → w009306
  w829572 : w605869 → w112353 → w470576 → w397796 → w009306 → w969428

theorem w014346 (o : v119115) (u : w005902) (q : w704677) (w573381 : w983438) (z : w705132) (y : w903279) : w230302 ∧ w909216 :=
  w901858 o u q w573381 (y.resolve z) (y.w795205 z (q.null o) (y.w644739 z)) (y.w829572 (q.w945307 o) (q.w543943 o)
    (y.w644739 z) (y.w074966 z (y.w531101 z (y.w111835 z) (y.w793606 z))) (y.w627659 z))
    (y.w759409 z o.w643805)

end w675311
