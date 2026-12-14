import P.M29184

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

def v015178 {R : Type} [CommRing R] {k N : ℕ} (B : Fin k → Fin N → R) (α : Fin k → Fin N) : R :=
  (Matrix.of fun a b => B a (α b)).det

def w926074 {n N : ℕ} (χ : v506607 n → v506607 N) (t : v506607 n) : Fin (n + 1) → v506607 N :=
  Fin.cons (χ t) fun j => fderiv ℂ χ t (w984732 j)

def w915377 : Prop := ∀ N k : ℕ,
  (∀ B : Fin k → v506607 N, (k.factorial : ℝ) * v376252 B = w142498 (v015178 B) ∧ (0 < v376252 B ↔ LinearIndependent ℂ B) ∧
    ∀ M : Matrix (Fin k) (Fin k) ℂ, v376252 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * v376252 B) ∧
  ∀ y : v506607 N, y ≠ 0 → (∀ V : Fin k → v506607 N,
      v376252 (Fin.cons y V : Fin (k + 1) → v506607 N) ≤ w142498 y ^ (k + 1) * ((∑ j, w189011 y (V j)) / k) ^ k) ∧
    ∀ V, w292380 (fun z => Real.log (w142498 z)) y V = w189011 y V ∧ 0 ≤ w189011 y V ∧ w189011 y V ≤ w142498 V / w142498 y ∧
      ∀ c a : ℂ, c ≠ 0 → w189011 (c • y) (c • V + a • y) = w189011 y V

def w889430 : Prop := ∀ (N n : ℕ) (C : Cone N n), IsCompact {y ∈ C.w715738 | w142498 y = 1} ∧
  (∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ), (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.w715738, ∀ V,
    C.v864413 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
  ∀ y ∈ C.w715738, (∀ c : ℂ, c ≠ 0 → c • y ∈ C.w715738 ∧ ∀ V, C.v864413 y V → C.v864413 (c • y) V) ∧
    (∃ V : Fin n → v506607 N, C.w012146 y (Fin.cons y V)) ∧
    (∀ B, C.w012146 y B → ∀ V, C.v864413 y V → V ∈ Submodule.span ℂ (Set.range B)) ∧
    (∀ V : Fin n → v506607 N, C.w012146 y (Fin.cons y V) → ∃ χ : v506607 n → v506607 N, AnalyticAt ℂ χ 0 ∧
      w926074 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.w012146 (χ t) (w926074 χ t)) ∧
    ∀ (χ : v506607 n → v506607 N) (t₀ : v506607 n), AnalyticAt ℂ χ t₀ → χ t₀ = y →
      (∀ᶠ t in 𝓝 t₀, C.w012146 (χ t) (w926074 χ t)) → ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.w715738] y, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t

def w599392 : Prop := ∀ (N n : ℕ) (C : Cone N n), ∃ K, C.w549286 K

def w527779 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), v935088 φ →
  (∃ H : v506607 N → Fin N → Fin N → ℂ, ContinuousOn H C.w715738 ∧ ∀ y ∈ C.w715738, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.v489398 δ φ y V = w098123 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.w715738, |φ y| ≤ b ∧ ∀ V, |C.v489398 δ φ y V| ≤ b * w189011 y V ∧ |w292380 φ y V| ≤ b * w189011 y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.v489398 δ φ (c • y) (c • V + a • y) = C.v489398 δ φ y V) ∧
  (∀ (X : ℂ → v506607 N) (B : ℂ → Fin (n + 1) → v506607 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.w012146 (X t) (B t)) → ContDiffAt ℝ 2 (fun t => w102475 δ φ (X t) (B t)) z ∧
      w292380 (fun t => w102475 δ φ (X t) (B t)) z 1 = C.v489398 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → v506607 N) (B : ℂ → Fin (n + 1) → v506607 N), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ B (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (B z)) →
      C.v867252 δ φ X = Real.circleAverage (fun z => w102475 δ φ (X z) (B z)) 0 1 - w102475 δ φ (X 0) (B 0)

def w296773 : Prop := ∀ (N : ℕ) (L : ℝ), ∃ b, ∀ (X : ℂ → v506607 N) (a : ℂ) (s : ℝ), 0 < s →
  DifferentiableOn ℂ X (ball a s) → (∀ z ∈ ball a s, X z ≠ 0) →
  IntegrableOn (fun z => w142498 (deriv X z) / w142498 (X z)) (ball a s) → ∫ z in ball a s, w142498 (deriv X z) / w142498 (X z) ≤ L →
    s ^ 2 * (w142498 (deriv X a) / w142498 (X a)) ≤ b * ∫ z in ball a s, w142498 (deriv X z) / w142498 (X z)

def v702385 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), v935088 φ → ∃ b, ∀ x X,
  C.v732368 x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.v732368 x (fun z => X (r * z)) ∧
    w075430 (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, w142498 (deriv X z) / w142498 (X z) ∧
    |C.v867252 δ φ X - C.v867252 δ φ fun z => X (r * z)| ≤ b * w075430 X * (-Real.log r)

def w817403 : Prop := ∀ (ι : Type) [Fintype ι] (f : ℂ → ι → ℂ), w021741 f → (∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) →
  ∃ g : ℂ → ι → ℂ, w021741 g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z ⬝ᵥ f z = 1

def v684548 : Prop := ∀ (N : ℕ) (P : ℂ → Fin N → Fin N → ℂ), w021741 P →
  (∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) * Matrix.of (P z) = Matrix.of (P z)) →
  ∃ U W : ℂ → Fin N → Fin N → ℂ, w021741 U ∧ w021741 W ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    Matrix.of (W z) * Matrix.of (U z) = 1 ∧ Matrix.of (P z) * Matrix.of (U z) = Matrix.of (U z) * Matrix.of (P 0)

def w431991 : Prop := ∀ (N n : ℕ) (C : Cone N n) (X : ℂ → v506607 N), w021741 X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ B L, C.w369756 T (fun z => X (r * z)) B L

def w879221 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (x : v506607 N) (D : ℝ), v935088 φ →
  x ∈ C.w715738 → C.w292626 x D → C.v741303 δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.v503759 δ φ ε x X ∧
    ε * (1 + w075430 X) ≤ η ∧ C.v867252 δ φ X ≤ D

def v703907 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (x : v506607 N) (ε : ℝ) (X : ℂ → v506607 N),
  v935088 φ → 0 < ε → C.v503759 δ φ ε x X →
    ∃ Y, w021741 Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.w715738

def w104547 : Prop := ∀ f : ℂ → ℂ, AnalyticOnNhd ℝ f (sphere 0 1) → ∃ a b : ℂ → ℂ,
  AnalyticOnNhd ℂ a (closedBall 0 1) ∧ AnalyticOnNhd ℂ b (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, f z = a z + star (b z)

def w813177 : Prop := ∀ (k : ℕ) (H : ℂ → Fin k → Fin k → ℂ), AnalyticOnNhd ℝ H (sphere 0 1) →
  (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef) → ∃ U : ℂ → Fin k → Fin k → ℂ,
    AnalyticOnNhd ℂ U (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (H z)

def w377882 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ T', ∀ X B L, C.w369756 T X B L → ∃ (η : ℂ → ℂ) (L' : _),
  AnalyticOnNhd ℂ η (closedBall 0 1) ∧ C.w369756 T' (fun z => exp (η z) • X z) B L' ∧
    (∀ z ∈ sphere (0 : ℂ) 1, w142498 (exp (η z) • X z) = 1) ∧ w075430 (fun z => exp (η z) • X z) ≤ w075430 X

def w838412 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), C.w570344 δ φ →
  ∃ (R e : ℕ) (σ : Fin R → _) (c : Fin R → Fin R → _), C.w250652 δ φ e σ c

def w563808 : Prop := ∀ (N R : ℕ) (c : v506607 N → Fin R → Fin R → ℂ) (S : Set (v506607 N)), ContDiffOn ℝ ∞ c {0}ᶜ →
  (∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) → IsCompact S → 0 ∉ S → (∀ y ∈ S, (Matrix.of (c y)).PosDef) →
  ∃ b ≥ 0, ∀ (X : ℂ → v506607 N) (η : ℂ → v506607 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
    (∃ a : ℂ, a • X z ∈ S) →
      -b * w189011 (X z) (deriv X z) ≤ w292380 (fun t => Real.log (w098123 (Matrix.of (c (X t))) (η t))) z 1

def w755805 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), C.w570344 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X B L, C.w369756 T X B L → (∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) → ∃ b : ℂ → Fin n → v506607 N, w646351 T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (Fin.cons (X z) (b z))) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.v489398 δ φ (X z) (b z j) ≤ n ∧ ∑ j, w189011 (X z) (b z j) ≤ A ∧
      Real.exp (-φ (X z)) ≤ v376252 (Fin.cons (X z) (b z) : Fin (n + 1) → v506607 N)) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X t) (t • b t j)) z 1 ≤ A * (1 + w075430 X)

def w289150 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0,
  ∃ E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N, ∀ y B L, C.w012146 y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ →
    ‖B‖ ≤ T → ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → E (y, L, 0) = y ∧
      ∀ v ∈ closedBall (0 : v506607 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.w715738 ∧
        ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a

def w116301 : Prop := ∀ (N n : ℕ) (C : Cone N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X B L V, C.w369756 T X B L →
  w646351 T V → V 0 = 0 → (∀ z ∈ closedBall (0 : ℂ) 1, C.v864413 (X z) (V z)) → ∃ Y, C.w505523 ρ T' X V Y

def w542443 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (ρ T : ℝ), v935088 φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X B L V Y, C.w369756 T X B L → w646351 T V → C.w505523 ρ T X V Y →
    CircleIntegrable (fun t => C.v867252 δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.v867252 δ φ (Y t)) 0 s ≤
      C.v867252 δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.v489398 δ φ (X z) (V z)) 0 1 + η)

def w521612 {N : ℕ} (X V : ℂ → v506607 N) (a : ℂ → ℂ) : ℝ := ∫ z in ball (0 : ℂ) 1,
  (w142498 (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / w142498 (X z)) • deriv X z) -
    w189011 (X z) (V z) * w142498 (deriv X z)) / w142498 (X z)

def w302656 : Prop := ∀ (N n : ℕ) (C : Cone N n) (ρ T : ℝ), 0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
  ∀ X B L V Y (a : ℂ → ℂ), C.w369756 T X B L → w646351 T V → C.w505523 ρ T X V Y →
    AnalyticOnNhd ℂ a (closedBall 0 1) → ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T →
    CircleIntegrable (fun t => w075430 fun z => exp (-t * a z) • Y t z) 0 s ∧
    Real.circleAverage (fun t => w075430 fun z => exp (-t * a z) • Y t z) 0 s ≤ w075430 X + s ^ 2 * (w521612 X V a + η)

def w258790 : Prop := ∀ (N : ℕ) (T : ℝ), ∃ T', ∀ (X V : ℂ → v506607 N) (A : ℝ), w646351 T X → w646351 T V →
  (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) → (∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1 ∧ w189011 (X z) (V z) ≤ A) →
  ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ T' ∧
    w521612 X V a ≤ (∫ z in ball (0 : ℂ) 1, w292380 (fun t => w189011 (X t) (V t)) z 1) + 2 * A * w075430 X

def w070781 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ), 0 ≤ δ → C.w570344 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X B L, C.w369756 T X B L → C.v732368 x X →
    (∀ Y, C.v732368 x Y → C.w464261 δ φ ε Y ≤ C.w464261 δ φ ε X + θ) →
      -C.v867252 δ φ X - A * ε * (1 + w075430 X) - η ≤ φ x

def w680348 : Prop := ∀ (N n : ℕ) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (x : v506607 N) (D : ℝ), 0 ≤ δ →
  C.w570344 δ φ → x ∈ C.w715738 → C.w292626 x D → C.v741303 δ x → -D ≤ φ x

end w439130.w772194
