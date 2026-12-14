import P.M61239

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

def w813131 : Prop := w155838 fun n V _ _ _ G => (∀ (g : E n → w427199 n) θ y₀, w693941 g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.w544493 (fun z => G.e (∑ j, θ z j • w833574 j) (f z)) y + G.e (∑ j, θ y j • w833574 j) (G.w544493 f y) = I • G.L (g y) (f y) ∧
      G.w544493 (fun z => G.L (g z) (f z)) y = G.L (g y) (G.w544493 f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, v024928 k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ v034485 (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ w368574 (fderiv ℝ W y)) ∧
      ∀ w, v034485 (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • v024928 k W y

def w361255 : Prop := ∀ (n : ℕ) (Z : w990568 n),
  (∀ c : w289150 n Z.M, w660551 c → w091285 c ∧ ∀ y ∈ c.target, w368574 (toP c y) ∧ w368574 (w255332 c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ w255332 (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : w289150 n Z.M, w091285 c → ∀ y ∈ c.target, toP c y ∘L w255332 c y = .id ℝ _ ∧ w255332 c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : w289150 n Z.M, w091285 c → w091285 c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (v159054 c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L v159054 c c' (c x) ∧ w255332 c' (c' x) = v159054 c c' (c x) ∘L w255332 c (c x) ∧
    v159054 c' c (c' x) ∘L v159054 c c' (c x) = .id ℝ _ ∧
    (w660551 c → w660551 c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ w368574 (v159054 c c' (c x)))) ∧
  (∀ c : w289150 n Z.M, (∀ x ∈ c.source, ∃ c', w091285 c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (v159054 c' c (c' x)).det) → w091285 c) ∧
  ∀ c : w289150 n Z.M, (∀ x ∈ c.source, ∃ c' : w289150 n Z.M, w660551 c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → w660551 c

def w670182 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : w451715 n V) (_Z : w990568 n), Prop) : Prop := w155838 fun n V _ _ _ G => ∀ Z : w990568 n, p n V G Z

def w592678 : Prop := w670182 fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, w091285 c → x ∈ c.source →
    u x = G.Γ (w255332 c (c x)) (G.rep u c (c x)) ∧
      ∀ c', w091285 c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (v159054 c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, w091285 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → w789560 (G.rep u)) ∧
  (∀ u : Z.M → V, w789560 (G.rep u) → w789560 (G.rep (G.w069117 u)) ∧ ∀ c, w091285 c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.w069117 u) c y = G.w544493 (G.rep u c) y) ∧
  ∀ (c : w289150 n Z.M) (K : Set (E n)) (f : E n → V), w091285 c → K ⊆ c.target → v359570 K f → w789560 (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.w069117 (G.ext c f) = G.ext c (G.w544493 f)

def w545398 : Prop := w670182 fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, w091285 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.w745287 a c) (c x)) → w789560 (G.w745287 a)) ∧
  (∀ c : w289150 n Z.M, w091285 c → ∀ y ∈ c.target, (∀ a, (w789560 (G.w745287 a) → ContDiffAt ℝ ∞ (G.w745287 a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.w745287 a c y (G.rep u c y)) ∧
      ∀ a', G.w745287 (a * a') c y = G.w745287 a c y * G.w745287 a' c y) ∧
    G.w745287 1 c y = 1 ∧ G.w745287 (fun _ => G.h) c y = G.h ∧ ∀ η, G.w745287 (fun x => G.e (η x)) c y = G.e (w959177 η c y)) ∧
  (∀ c : w289150 n Z.M, w660551 c → ∀ y ∈ c.target, (w646849 Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => w646849 Z.g c z j k) y) ∧ G.w745287 (fun _ => G.N) c y = G.N ∧
    G.w745287 (fun x => G.L (Z.g x)) c y = G.L (w646849 Z.g c y) ∧ G.w745287 (fun x => G.Λ (Z.g x)) c y = G.Λ (w646849 Z.g c y) ∧
    G.w745287 (fun x => G.σ (Z.g x)) c y = G.σ (w646849 Z.g c y) ∧
    (∀ μ, G.w745287 (fun x => G.w076561 (μ x)) c y = G.w076561 (w225892 μ c y) ∧ G.w745287 (fun x => G.w128196 (μ x)) c y = G.w128196 (w225892 μ c y)) ∧
    (∀ w, G.w745287 (fun x => G.w136914 (w x)) c y = G.w136914 (w996800 w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = w229792 Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    w789560 (G.w745287 a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def w737130 : Prop := ∀ (n : ℕ) (Z : w990568 n) (c c' : w289150 n Z.M) (x : Z.M), w660551 c → w660551 c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, v113175 μ c W x → v113175 μ c' (fun y => v159054 c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, v113175 μ c (w996800 w c) x → v113175 μ c' (w996800 w c') x) ∧ (∀ Ω : Z.M → ℂ, v256876 (n := n) Ω → w608761 (w229792 Ω c) (c x)) ∧
    w646849 Z.g c (c x) = pull (v159054 c c' (c x)) (w646849 Z.g c' (c' x))

def w047460 : Prop := ∀ (n : ℕ) (Z : w990568 n), ∃ μ, Z.w188144 μ

structure w442380 {n m : ℕ} (Z : w990568 n) (c : Fin m → w289150 n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  w499379 : ∀ l, w660551 (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, v359570 (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def w513441 : Prop := (∀ (n : ℕ) (Z : w990568 n) (c : Z.M → w289150 n Z.M) (U : Z.M → Set (E n)),
    (∀ x, w660551 (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), w442380 Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', v359570 K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), v359570 K χ → v359570 K fun y => β (χ y) (f y)

def w225675 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) (Z : w990568 n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def w245994 : Prop := w670182 fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, w789560 (G.rep u) → w789560 (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.w188144 μ → ∀ c : w289150 n Z.M, w091285 c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : w289150 n Z.M) (K : Set (E n)), w091285 c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * w225675 G Z u (c.symm y) ∧ w225675 G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def w016441 : Prop := w670182 fun _ _ _ _ _ G Z => Nonempty (v827334 G Z)

def w241710 : Prop := w170443 fun n V _ _ _ G Z K =>
  (∀ s, Continuous (w225675 G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, w225675 G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, w225675 G Z (K.ι s') x ≤ ε * w225675 G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : w289150 n Z.M) (A : Set (E n)), w091285 c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, v359570 A f → K.ι s = G.ext c f → ‖s‖ ≤ C * w079641 f) ∧
  (∀ (m : ℕ) (c : Fin m → w289150 n Z.M) (A : Fin m → Set (E n)), (∀ l, w091285 (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, w091285 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, w091285 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def w098318 : Prop := w170443 fun n V _ _ _ G Z K => (∀ a, w789560 (G.w745287 a) → K.w140551 (K.v847465 a) a) ∧
  (∀ X a, K.w140551 X a → K.v847465 a = X) ∧ (∀ u, w789560 (G.rep u) → K.ι (K.v489398 u) = u) ∧
  (∀ y ∈ K.P.v784864, ∃ a, w789560 (G.w745287 a) ∧ K.w140551 y a) ∧ K.w140551 K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.w140551 K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.w140551 X a →
    K.w140551 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : w289150 n Z.M) s, w660551 c → ∀ y ∈ c.target, G.rep (K.ι (K.P.w199037 s)) c y = G.w317159 (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.v809484 s)) c y = G.w323049 (G.rep (K.ι s) c) y

def w287833 : Prop := w170443 fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def w525190 : Prop := w170443 fun _ _ _ _ _ _ _ K => K.P.w921563

section w930441
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n}

def w238708 (G : w451715 n V) (c : w289150 n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def w689088 (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, v359570 A f → (∃ A', v359570 A' (F f)) ∧ w079641 (F f) ≤ M * w079641 f ∧
  ∀ A' f' (a : ℂ), v359570 A' f' → F (a • f + f') = a • F f + F f'

def w660249 (K : v827334 G Z) {m : ℕ} (c : Fin m → w289150 n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, w238708 G (c l) (fun y => χ l y • 1) (w228493 κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end w930441

def w229461 : Prop := w170443 fun n V _ _ _ G Z K => ∀ (c : w289150 n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), w091285 c →
  A ⊆ c.target → v359570 A α → v359570 A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), w689088 F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = w238708 G c α F β (K.ι s)

def w073652 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : w189363 S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  w170443 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → w289150 n Z.M) A χ κ J, w442380 Z c A χ → w163219 κ → w660249 K c χ κ J →
    p K.S K.P J

def w084796 : Prop := w170443 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → w289150 n Z.M) A χ κ, w442380 Z c A χ →
  w163219 κ → ∃ J, w660249 K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def w839599 : Prop := w073652 fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def w547575 : Prop := w073652 fun _ _ _ P J => ∀ b ∈ P.v784864, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def w297855 : Prop := w073652 fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def w421123 : Prop := w073652 fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def w280773 : Prop := ∀ (n : ℕ) (Z₀ Z : w990568 n) (Φ : Z₀.M ≃ₜ Z.M),
  (w826695 Φ → w826695 Φ.symm ∧ ∀ c, w091285 c → w091285 (v037707 Φ c)) ∧
  (w844029 Φ → w826695 Φ ∧ ∀ c, w660551 c → w660551 (v037707 Φ c))

def w424814 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : w451715 n V) (Z₀ Z : w990568 n) (w728728 : v827334 G Z₀) (_K : v827334 G Z) (w893854 : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  w170443 fun n V _ _ _ G Z K => ∀ (Z₀ : w990568 n) (K₀ : v827334 G Z₀) (Φ : Z₀.M ≃ₜ Z.M), w826695 Φ → p n V G Z₀ Z K₀ K Φ

def w440232 : Prop := w424814 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, w714790 K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def w192568 : Prop := w424814 fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', w714790 K₀ K Φ e → w714790 K K₀ Φ.symm e' →
  K.P.v991277 K₀.P e e' ∧ ∀ X a, K.w140551 X a → ∀ c c₀, w091285 c → w091285 c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (v978183 e e' X s)) c₀ (c₀ x) = (G.Γ (v159054 c₀ (v037707 Φ c) (c₀ x)) * G.w745287 a c (c (Φ x)) *
      G.Γ (v159054 (v037707 Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def w451723 : Prop := w424814 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', w714790 K₀ K Φ e → w714790 K K₀ Φ.symm e' →
  w244907 Φ → w189363.w418408 K₀.d (v978183 e e' K.P.L - K₀.P.L)

def w906896 : Prop := w170443 fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, w645109 μ →
  K.w140551 (K.w076561 μ) (fun x => G.w076561 (μ x)) ∧ K.w140551 (K.w128196 μ) (fun x => G.w128196 (μ x)) ∧ Commute (v676901 (K.w076561 μ)) K.P.w199037 ∧
  w654877 K.P.N (K.w076561 μ) (-2) ∧ (∀ u v, K.P.Q (K.w076561 μ u) v = K.P.Q u (K.w128196 μ v)) ∧ (w148085 μ → w189363.w418408 K.P.w199037 (K.w076561 μ))

def w059941 : Prop := ∀ n : ℕ, w825295 fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def w166674 : Prop := ∀ (n : ℕ) (Z₀ : w990568 n), w825295 fun B _ _ _ => ∀ (O : Set B) (Z : B → w990568 n) Φ μ 𝓢,
  w111623 O Z Z₀ Φ μ 𝓢 → ∀ t : O, w826695 (Φ t) ∧ (∀ v, w645109 (μ t v)) ∧
    ∀ (a : ℂ) v w x, v034485 (μ t (a • v + w) x) = a • v034485 (μ t v x) + v034485 (μ t w x)

def w847293 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : w451715 n V) (Z₀ : w990568 n) (K₀ : v827334 G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (w691563 : Set B) (Z : B → w990568 n) (K : ∀ t, v827334 G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (w771020 : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (w985096 : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  w170443 fun n V _ _ _ G Z₀ K₀ => w825295 fun B _ _ _ => ∀ (O : Set B) (Z : B → w990568 n) (K : ∀ t, v827334 G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), w111623 O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, w714790 K₀ (K t) (Φ t) (e t) ∧ w714790 (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def w112862 : Prop := w847293 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => v978183 (e t) (e' t) (K t).P.σ) O
def w357411 : Prop := w847293 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  w885145 (fun t => v978183 (e t) (e' t) (K t).P.N - v978183 (e s) (e' s) (K s).P.N -
    (2 : ℂ) • v978183 (e s) (e' s) ((K s).w076561 (μ s (t - s)) + (K s).w128196 (μ s (t - s)))) s
def w589592 : Prop := w847293 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def v703907 : Prop := w170443 fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), w189363.w977758 K.P.w199037 u a →
  (v780494 n 0 (K.P.N - K.P.h)).completion u = u → v780494 n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : w289150 n Z.M) (f : E n → V), w660551 c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.w317159 f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.w199037 s = a

def w614078 : Prop := w170443 fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.w712746ᗮ →
  (∀ x, v780494 n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ v780494 n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : w289150 n Z.M) (f : E n → V), w660551 c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.w317159 f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.w712746ᗮ ∧ K.P.w199037 s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ v780494 n k (G.N + G.h) (K.ι s x) = K.ι s x

structure w056416 : Prop where
  (w160042 : w237326) (A1 : w580170) (A2 : w805717) (w945029 : w653380)
  (w971503 : w085210) (w101995 : v190684) (w529457 : w573789) (w553107 : w115054) (w399263 : w990077) (w442963 : v652689) (w455145 : v687229)
  (w959108 : w797542)
  (w400965 : w175199) (w979360 : w613263) (G2 : w306521) (w792351 : w451153) (w172155 : w544336) (w557516 : w779446) (w167404 : w938880)
  (w914779 : w799279)
  (w926895 : w143577) (E2 : w586196) (w209888 : w907717) (w248003 : w527398) (E6 : w535722) (E7 : w210329) (E8 : w813131) (w105420 : w059941)
  (M0 : w211864)

structure v285448 : Prop extends w056416 where
  (D1 : w361255) (D2 : w592678) (w033410 : w545398) (w525505 : w737130) (w799655 : w513441) (w788566 : w245994) (w119529 : w241710)
  (w655658 : w098318) (w047994 : w280773) (w847787 : w229461)

structure w623878 : Prop extends v285448 where
  (w254642 : w820133) (w774718 : w305097) (K1 : w906896) (w260135 : w440232) (w645496 : w192568) (w239012 : w451723) (w844658 : w166674)

structure w775258 : Prop where
  w160042 : w237326
  A1 : w580170
  A2 : w805717
  w800264 : w580170 → w650347
  w029086 : w120820
  w771673 : w237326 → w580170 → w650347 → w120820 → w688390
  w456837 : w237326 → w580170 → w650347 → w120820 → w071837
  w945029 : w580170 → w688390 → w071837 → w653380
  C0 : w580170 → w211864 → w839393
  C1 : w211864 → w590136
  w171972 : w804453 → w285585 → w068017
  w534748 : w211864 → w804453 → w590948 → w285585 → w839393 → w223993
  w790561 : w048899 → w590136 → w223993 → w292071
  w971503 : w580170 → w805717 → w085210
  w643057 : w158429
  w101995 : w085210 → w158429 → v190684
  w529457 : w085210 → v190684 → w573789
  w553107 : w085210 → v190684 → w573789 → w115054
  w399263 : w580170 → w085210 → v190684 → w115054 → w990077
  w442963 : w805717 → w085210 → v190684 → w115054 → w990077 → v652689
  w455145 : w580170 → w085210 → v190684 → w115054 → w990077 → v652689 → v687229
  w493630 : w085210 → v652689 → w020563
  w959108 : w580170 → w085210 → w990077 → v652689 → w020563 → w797542
  w400965 : w175199
  w979360 : w613263
  G2 : w175199 → w306521
  w792351 : w175199 → w306521 → w451153
  w172155 : w580170 → w805717 → w175199 → w306521 → w451153 → w544336
  w557516 : w580170 → w175199 → w306521 → w451153 → w544336 → w779446
  w167404 : w580170 → w175199 → w306521 → w451153 → w544336 → w779446 → w938880
  w914779 : w580170 → w451153 → w799279
  w926895 : w175199 → w451153 → w143577
  E2 : w306521 → w451153 → w143577 → w586196
  w209888 : w907717
  w608183 : w559706
  w248003 : w143577 → w559706 → w527398
  E6 : w559706 → w535722
  E7 : w613263 → w559706 → w527398 → w813131 → w210329
  E8 : w175199 → w451153 → w143577 → w813131
  w105420 : w059941
  D1 : w056416 → w361255
  D2 : w056416 → w361255 → w592678
  w033410 : w056416 → w361255 → w737130 → w545398
  w525505 : w056416 → w361255 → w737130
  w384949 : w056416 → w361255 → w545398 → w047460
  w799655 : w056416 → w361255 → w513441
  w788566 : w056416 → w361255 → w592678 → w545398 → w245994
  w344450 : v285448 → w047460 → w016441
  w119529 : w056416 → w361255 → w592678 → w545398 → w245994 → w241710
  w655658 : w056416 → w361255 → w592678 → w545398 → w513441 → w245994 → w241710 → w098318
  w796014 : v285448 → w287833
  w193701 : v285448 → w287833 → w525190
  w047994 : w361255 → w280773
  w847787 : w056416 → w592678 → w513441 → w241710 → w229461
  w585370 : v285448 → w084796
  w153466 : v285448 → w839599
  w710860 : v285448 → w547575
  w507425 : v285448 → w297855
  w314734 : v285448 → w421123
  w774718 : v285448 → w305097
  K1 : v285448 → w906896
  w260135 : v285448 → w440232
  w645496 : v285448 → w440232 → w192568
  w239012 : v285448 → w192568 → w451723
  w844658 : v285448 → w166674
  w486047 : w623878 → w112862
  w108747 : w623878 → w357411
  w740591 : w623878 → w589592
  T1 : w623878 → v703907
  w074002 : w623878 → v703907 → w614078
  w130405 : w623878 → w012867
  w306342 : w623878 → w775204
  w032855 : w623878 → w112862 → w357411 → w589592 → w036057
  w045111 : w623878 → w614078 → w162955

structure v119115 : Prop where
  (M0 : w211864) (w064955 : w804453) (w882884 : w590948) (w030224 : w285585) (S1 : w048899)

structure v426013 : Prop extends w623878 where
  (w130405 : w012867) (w306342 : w775204) (w032855 : w036057) (w045111 : w162955) (w074002 : w614078)
  (C1 : w590136) (w171972 : w068017) (w534748 : w223993) (w790561 : w292071) (w064955 : w804453)

theorem w775258.lib (R : w775258) (o : v119115) : w056416 :=
  have a3 := R.w800264 R.A1
  have w747348 := R.w971503 R.A1 R.A2
  have w462446 := R.w101995 w747348 R.w643057
  have w810668 := R.w529457 w747348 w462446
  have w623347 := R.w553107 w747348 w462446 w810668
  have w355749 := R.w399263 R.A1 w747348 w462446 w623347
  have w331617 := R.w442963 R.A2 w747348 w462446 w623347 w355749
  have g2 := R.G2 R.w400965
  have w731638 := R.w792351 R.w400965 g2
  have w969539 := R.w172155 R.A1 R.A2 R.w400965 g2 w731638
  have w120277 := R.w557516 R.A1 R.w400965 g2 w731638 w969539
  have e1 := R.w926895 R.w400965 w731638
  have w574061 := R.w248003 e1 R.w608183
  have w734877 := R.E8 R.w400965 w731638 e1
  ⟨R.w160042, R.A1, R.A2, R.w945029 R.A1 (R.w771673 R.w160042 R.A1 a3 R.w029086) (R.w456837 R.w160042 R.A1 a3 R.w029086), w747348, w462446, w810668, w623347, w355749, w331617,
    R.w455145 R.A1 w747348 w462446 w623347 w355749 w331617, R.w959108 R.A1 w747348 w355749 w331617 (R.w493630 w747348 w331617), R.w400965, R.w979360, g2, w731638, w969539, w120277, R.w167404 R.A1 R.w400965 g2 w731638 w969539 w120277,
    R.w914779 R.A1 w731638, e1, R.E2 g2 w731638 e1, R.w209888, w574061, R.E6 R.w608183, R.E7 R.w979360 R.w608183 w574061 w734877, w734877, R.w105420, o.M0⟩

theorem w775258.calc (R : w775258) (o : v119115) : v285448 :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.w033410 l d1 (R.w525505 l d1)
  have w531433 := R.w799655 l d1
  have w644158 := R.w788566 l d1 d2 d3
  have w624631 := R.w119529 l d1 d2 d3 w644158
  ⟨l, d1, d2, d3, R.w525505 l d1, w531433, w644158, w624631, R.w655658 l d1 d2 d3 w531433 w644158 w624631, R.w047994 d1, R.w847787 l d2 w531433 w624631⟩

theorem w775258.w218691 (R : w775258) (o : v119115) : w820133 := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.w344450 c (R.w384949 c.tow056416 c.D1 c.w033410) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.w799655.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.w499379 x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.w248003.1 n
  obtain ⟨J, w513829, hb, hs⟩ := R.w585370 c n V G Z K m _ A χ κ hp hκ
  have h2 := R.w153466 c n V G Z K m _ A χ κ J hp hκ w513829
  have hP : K.P.w652286 := ⟨R.w193701 c (R.w796014 c) n V G Z K, J, hs, hb, h2.1, R.w710860 c n V G Z K m _ A χ κ J hp hκ w513829, h2.2,
    R.w507425 c n V G Z K m _ A χ κ J hp hκ w513829, R.w314734 c n V G Z K m _ A χ κ J hp hκ w513829⟩
  exact ⟨hP, (c.w529457 K.S K.P hP).2.1⟩

theorem w775258.v651521 (R : w775258) (o : v119115) : v426013 :=
  have c := R.calc o
  have w042049 := R.w645496 c (R.w260135 c)
  have h : w623878 := ⟨c, R.w218691 o, R.w774718 c, R.K1 c, R.w260135 c, w042049, R.w239012 c w042049, R.w844658 c⟩
  have t2 := R.w074002 h (R.T1 h)
  have w915672 := R.w534748 o.M0 o.w064955 o.w882884 o.w030224 (R.C0 R.A1 o.M0)
  ⟨h, R.w130405 h, R.w306342 h, R.w032855 h (R.w486047 h) (R.w108747 h) (R.w740591 h), R.w045111 h t2, t2, R.C1 o.M0, R.w171972 o.w064955 o.w030224, w915672,
    R.w790561 o.S1 (R.C1 o.M0) w915672, o.w064955⟩

end w675311.w776185
