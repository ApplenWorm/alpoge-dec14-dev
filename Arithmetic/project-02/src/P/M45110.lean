import P.M18323

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

variable {N n : ℕ}

def v279246 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) (c : v506607 R) : v506607 P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  w512112 : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  w990904 : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.w715738,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (w512112 l)) = MvPolynomial.eval y (∑ l', A l' * w512112 l')
  fibre : ∀ y ∈ toCone.w715738, (∀ c, toCone.v864413 y (v279246 field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, v279246 value y c = 0 → v279246 field y c = 0) ∧
    (∃ c, v279246 field y c = y ∧ v279246 value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.v864413 y V → ∃ c, v279246 field y c = V) ↔ ∃ l, MvPolynomial.eval y (w512112 l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def v668078 : Set (v506607 N) := {y ∈ C.w715738 | ∃ l, MvPolynomial.eval y (C.w512112 l) ≠ 0}

def v157218 (y : v506607 N) (c : Fin n → v506607 C.R) : Fin (n + 1) → v506607 C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => v279246 C.value y (c j)

def v359387 (y : v506607 N) (c : Fin n → v506607 C.R) : Prop := y ∈ C.w715738 ∧ LinearIndependent ℂ (C.v157218 y c)

def w102475 (δ : ℝ) (φ : v506607 N → ℝ) (y : v506607 N) (c : Fin n → v506607 C.R) : ℝ :=
  (1 + δ) * Real.log (v376252 (C.v157218 y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (w142498 y) + φ y

def w549286 (K : v506607 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.w715738 ∧
  (∀ y ∈ C.w715738, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → v506607 N) (c : ℂ → Fin n → v506607 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.v359387 (X t) (c t)) →
      w292380 (fun t => Real.log (v376252 (C.v157218 (X t) (c t)))) z 1 = w098123 (Matrix.of (K (X z))) (deriv X z)

def w374000 (X : ℂ → v506607 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.v668078

def w292626 (x : v506607 N) (D : ℝ) : Prop := ∀ X, C.w374000 X → X 0 = x → w189011 x (deriv X 0) ≤ D

def v741303 (δ : ℝ) (x : v506607 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → v506607 N) (c : ℂ → Fin n → v506607 C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (X z) (c z)) →
    C.w102475 δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.w102475 δ 0 (X z) (c z)) 0 1

def w362971 (T : ℝ) (X : ℂ → v506607 N) (c : ℂ → Fin n → v506607 C.R) (L : ℂ → Fin (n + 1) → v506607 C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738 ∧ ∀ a b, L z a ⬝ᵥ C.v157218 (X z) (c z) b = if a = b then 1 else 0) ∧
    w646351 T X ∧ w646351 T c ∧ w646351 T L

def w538283 (x : v506607 N) (A : ℝ) : Prop := ∀ c : Fin n → v506607 C.R, v376252 (C.v157218 x c) ≤
  Real.exp A * w142498 x ^ ((n + 1) * C.k) * v376252 (Fin.cons x fun j => v279246 C.field x (c j) : Fin (n + 1) → v506607 N)

end Pair

structure w109341 (N n : ℕ) extends Pair N n where
  w290733 : v506607 N → Fin N → Fin N → ℂ
  w228863 : toPair.w549286 w290733

namespace w109341
variable (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ)

def v489398 (y V : v506607 N) : ℝ :=
  (1 + δ) * w098123 (Matrix.of (C.w290733 y)) V - ((n + 1) * (C.k + 1) - δ) * w189011 y V + w292380 φ y V

def w150587 (y : v506607 N) : Prop := ∃ c, C.v359387 y c ∧ ∑ j, C.v489398 δ φ y (v279246 C.field y (c j)) < n ∧
  Real.exp (-φ y) * w142498 y ^ ((n + 1) * (C.k + 1)) < v376252 (C.v157218 y c)

def w570344 : Prop := v935088 φ ∧ ∀ y ∈ C.w715738, C.w150587 δ φ y

def w034933 (y : v506607 N) : ℝ := sInf {a | ∃ ψ, C.w570344 δ ψ ∧ ψ y = a}

def v867252 (X : ℂ → v506607 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.v489398 δ φ (X z) (deriv X z)

def w464261 (ε : ℝ) (X : ℂ → v506607 N) : ℝ := w189011 (X 0) (deriv X 0) - C.v867252 δ φ X - ε * w075430 X

def v732368 (x : v506607 N) (X : ℂ → v506607 N) : Prop := C.toPair.w374000 X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => w142498 (deriv X z) / w142498 (X z)) (ball 0 1)

def v503759 (ε : ℝ) (x : v506607 N) (X : ℂ → v506607 N) : Prop :=
  C.v732368 x X ∧ ∀ Y, C.v732368 x Y → C.w464261 δ φ ε Y ≤ C.w464261 δ φ ε X

def w250652 (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.w715738, w142498 y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.v359387 y c →
    (∀ ξ : v506607 C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → w142498 (fun j => ξ ⬝ᵥ v279246 C.value y (c j)) =
      w098123 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.v489398 δ φ y (v279246 C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ v376252 (C.v157218 y c)

end w109341

def w245994 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.w715738, (∃ c, C.v359387 y c) ∧
  (∀ c, C.v359387 y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), v279246 C.value y b = a₀ • C.v157218 y c 0 +
      ∑ j, a j • v279246 C.value y (c j) ∧ v279246 C.field y b = a₀ • y + ∑ j, a j • v279246 C.field y (c j)) ∧
    (y ∈ C.v668078 ↔ C.w012146 y (Fin.cons y fun j => v279246 C.field y (c j)))) ∧
  (y ∈ C.v668078 → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.v668078) ∧ ∃ A, ∀ᶠ x in 𝓝[C.w715738] y, C.w538283 x A) ∧
  ∀ (χ : v506607 n → v506607 N) (t₀ : v506607 n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.v668078 →
    (∀ᶠ t in 𝓝 t₀, C.w012146 (χ t) (w926074 χ t)) → ∃ c : v506607 n → Fin n → v506607 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.v359387 (χ t) (c t) ∧ ∀ j, v279246 C.field (χ t) (c t j) = fderiv ℂ χ t (w984732 j)

def w599392 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.w549286 K

def w527779 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), v935088 φ →
  (∃ H : v506607 N → Fin N → Fin N → ℂ, ContinuousOn H C.w715738 ∧ ∀ y ∈ C.w715738, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.v489398 δ φ y V = w098123 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.w715738, |φ y| ≤ b ∧ ∀ V, |C.v489398 δ φ y V| ≤ b * w189011 y V ∧ |w292380 φ y V| ≤ b * w189011 y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.v489398 δ φ (c • y) (c • V + a • y) = C.v489398 δ φ y V) ∧
  (∀ (X : ℂ → v506607 N) (c : ℂ → Fin n → v506607 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.v359387 (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.w102475 δ φ (X t) (c t)) z ∧
      w292380 (fun t => C.w102475 δ φ (X t) (c t)) z 1 = C.v489398 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → v506607 N) (c : ℂ → Fin n → v506607 C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (X z) (c z)) → C.v867252 δ φ X =
      Real.circleAverage (fun z => C.w102475 δ φ (X z) (c z)) 0 1 - C.w102475 δ φ (X 0) (c 0)

def v702385 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), v935088 φ → ∃ b, ∀ x X,
  C.v732368 x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.v732368 x (fun z => X (r * z)) ∧
    w075430 (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, w142498 (deriv X z) / w142498 (X z) ∧
    |C.v867252 δ φ X - C.v867252 δ φ fun z => X (r * z)| ≤ b * w075430 X * (-Real.log r)

def w952106 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → v506607 N), w021741 X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.w362971 T (fun z => X (r * z)) c L

def w970130 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → v506607 N) (Y : ℂ → v506607 N), (∀ i, C.w374000 (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.v668078 → C.w374000 Y

def w879221 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (x : v506607 N) (D : ℝ), v935088 φ →
  x ∈ C.v668078 → C.toPair.w292626 x D → C.toPair.v741303 δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.v503759 δ φ ε x X ∧
    ε * (1 + w075430 X) ≤ η ∧ C.v867252 δ φ X ≤ D

def v703907 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (x : v506607 N) (ε : ℝ) (X : ℂ → v506607 N),
  v935088 φ → 0 < ε → C.v503759 δ φ ε x X →
    ∃ Y, w021741 Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.w715738

def w239966 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.w362971 T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.w369756 T X B M → C.w369756 T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.w362971 T' (fun z => exp (η z) • X z) c L'

def w838412 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), C.w570344 δ φ →
  ∃ h, C.w250652 δ φ h

def w663123 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), C.w570344 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.w362971 T X c L → (∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) → ∃ b : ℂ → Fin n → v506607 C.R, w646351 T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.v489398 δ φ (X z) (v279246 C.field (X z) (b z j)) ≤ n ∧
      ∑ j, w189011 (X z) (v279246 C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ v376252 (C.v157218 (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X t) (t • v279246 C.field (X t) (b t j))) z 1 ≤ A * (1 + w075430 X)

def v078632 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : v506607 N × v506607 C.R → v506607 N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = v279246 C.field y c) ∧ ∀ c ∈ closedBall (0 : v506607 C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.w715738 → E (y, c) ∈ insert 0 C.w715738) ∧ (y ∈ C.v668078 → E (y, c) ∈ insert 0 C.v668078)

def w116301 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → v506607 C.R),
  C.w362971 T X c L → w646351 T b → w646351 T' (fun z => z • v279246 C.field (X z) (b z)) ∧
    ∃ Y, C.w505523 ρ T' X (fun z => z • v279246 C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.v668078 → Y t z ∈ C.v668078

def w542443 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (ρ T : ℝ), v935088 φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.w362971 T X c L → w646351 T V → C.w505523 ρ T X V Y →
    CircleIntegrable (fun t => C.v867252 δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.v867252 δ φ (Y t)) 0 s ≤
      C.v867252 δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.v489398 δ φ (X z) (V z)) 0 1 + η)

def w070781 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), 0 ≤ δ → C.w570344 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.w362971 T X c L → C.w369756 T X B M → C.v732368 x X →
    C.w538283 x v → (∀ Y, C.v732368 x Y → C.w464261 δ φ ε Y ≤ C.w464261 δ φ ε X + θ) →
      -C.v867252 δ φ X - A * ε * (1 + w075430 X) - η - v ≤ φ x

def w680348 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (x : v506607 N) (D v : ℝ), 0 ≤ δ →
  C.w570344 δ φ → x ∈ C.v668078 → C.toPair.w292626 x D → C.toPair.v741303 δ x → C.w538283 x v → -D - v ≤ φ x

end w439130.w772194.v795747
