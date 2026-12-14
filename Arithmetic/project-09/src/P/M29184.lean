import P.M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

variable {N n : ℕ}

def w466165 (G : MvPolynomial (Fin N) ℂ) (y : v506607 N) : v506607 N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  w492881 : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + w492881 = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : v506607 N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin w492881 → Fin count,
    LinearIndependent ℂ (fun a => w466165 (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def v376252 {k : ℕ} (B : Fin k → v506607 N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def w189011 (y V : v506607 N) : ℝ := (w142498 y * w142498 V - ‖star y ⬝ᵥ V‖ ^ 2) / w142498 y ^ 2

def w098123 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : v506607 k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def v935088 (φ : v506607 N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def w075430 (X : ℂ → v506607 N) : ℝ := ∫ z in ball (0 : ℂ) 1, w142498 (deriv X z) / w142498 (X z)

def w102475 (δ : ℝ) (φ : v506607 N → ℝ) (y : v506607 N) (B : Fin (n + 1) → v506607 N) : ℝ :=
  (1 + δ) * Real.log (v376252 B) - (n + 1 - δ) * Real.log (w142498 y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def w021741 (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def w646351 (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def w715738 : Set (v506607 N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def v864413 (y V : v506607 N) : Prop := ∀ j, w466165 (C.eqn j) y ⬝ᵥ V = 0

def w012146 (y : v506607 N) (B : Fin (n + 1) → v506607 N) : Prop :=
  y ∈ C.w715738 ∧ (∀ a, C.v864413 y (B a)) ∧ LinearIndependent ℂ B

def w549286 (K : v506607 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.w715738 ∧
  (∀ y ∈ C.w715738, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → v506607 N) (B : ℂ → Fin (n + 1) → v506607 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.w012146 (X t) (B t)) →
      w292380 (fun t => Real.log (v376252 (B t))) z 1 = w098123 (Matrix.of (K (X z))) (deriv X z)

def w374000 (X : ℂ → v506607 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.w715738

def w292626 (x : v506607 N) (D : ℝ) : Prop := ∀ X, C.w374000 X → X 0 = x → w189011 x (deriv X 0) ≤ D

def v741303 (δ : ℝ) (x : v506607 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → v506607 N) (B : ℂ → Fin (n + 1) → v506607 N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (B z)) →
    w102475 δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => w102475 δ 0 (X z) (B z)) 0 1

def w849446 (X : ℂ → v506607 N) (B : ℂ → Fin n → v506607 N) (L : ℂ → Fin (n + 1) → v506607 N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N) b = if a = b then 1 else 0

def w369756 (T : ℝ) (X : ℂ → v506607 N) (B : ℂ → Fin n → v506607 N) (L : ℂ → Fin (n + 1) → v506607 N) : Prop :=
  C.w849446 X B L ∧ w646351 T X ∧ w646351 T B ∧ w646351 T L

def w505523 (ρ T : ℝ) (X V : ℂ → v506607 N) (Y : ℂ → ℂ → v506607 N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.w715738) ∧
  ∃ (W : ℂ → v506607 N) (R : ℂ → ℂ → v506607 N), w646351 T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, w646351 T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure w109341 (N n : ℕ) extends Cone N n where
  w290733 : v506607 N → Fin N → Fin N → ℂ
  w228863 : toCone.w549286 w290733

namespace w109341
variable (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ)

def v489398 (y V : v506607 N) : ℝ :=
  (1 + δ) * w098123 (Matrix.of (C.w290733 y)) V - (n + 1 - δ) * w189011 y V + w292380 φ y V

def w150587 (y : v506607 N) : Prop := ∃ V : Fin n → v506607 N, C.w012146 y (Fin.cons y V) ∧
  ∑ j, C.v489398 δ φ y (V j) < n ∧ Real.exp (-φ y) * w142498 y ^ (n + 1) < v376252 (Fin.cons y V : Fin (n + 1) → v506607 N)

def w570344 : Prop := v935088 φ ∧ ∀ y ∈ C.w715738, C.w150587 δ φ y

def w034933 (y : v506607 N) : ℝ := sInf {a | ∃ ψ, C.w570344 δ ψ ∧ ψ y = a}

def v867252 (X : ℂ → v506607 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.v489398 δ φ (X z) (deriv X z)

def w464261 (ε : ℝ) (X : ℂ → v506607 N) : ℝ := w189011 (X 0) (deriv X 0) - C.v867252 δ φ X - ε * w075430 X

def v732368 (x : v506607 N) (X : ℂ → v506607 N) : Prop := C.w374000 X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => w142498 (deriv X z) / w142498 (X z)) (ball 0 1)

def v503759 (ε : ℝ) (x : v506607 N) (X : ℂ → v506607 N) : Prop :=
  C.v732368 x X ∧ ∀ Y, C.v732368 x Y → C.w464261 δ φ ε Y ≤ C.w464261 δ φ ε X

def w250652 {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.w715738, w142498 y = 1 →
    (∀ i, C.v864413 y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.v864413 y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → v506607 N, C.w012146 y (Fin.cons y b) →
      (∀ ξ : v506607 N, ξ ⬝ᵥ y = 0 → w142498 (fun j => ξ ⬝ᵥ b j) =
        w098123 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.v489398 δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ v376252 (Fin.cons y b : Fin (n + 1) → v506607 N)

end w109341

end w439130.w772194
