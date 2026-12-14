import P.M20993

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace w675311.w776185

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev w427199 (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def w833574 (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def w391106 (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def w473444 (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def w368574 (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def v511422 (A : E n →L[ℝ] E n) : w427199 n := Matrix.of fun i j => A (Pi.single j 1) i
def v034485 (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + w473444 n ∘L X ∘L w473444 n)

def pull (A : E n →L[ℝ] E n) (g : w427199 n) : w427199 n := (v511422 A)ᵀ * g * (v511422 A).map (starRingEnd ℂ)

def w044465 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def v024928 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure w451715 (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  w819849 : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  w221971 : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  w070244 : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  w657634 : ∀ X, i X w819849 = 0
  cyc : ∀ W : Submodule ℂ V, w819849 ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  w586915 : ∀ A, Γ A w819849 = w819849
  w076431 : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  w745872 : ∀ ξ u v, q (e ξ u) v = q u (e (w391106 ξ) v)
  w168633 : ∀ X u v, q (i X u) v = q u (i X v)
  w219955 : ∀ u v, starRingEnd ℂ (q u v) = q v u
  w243277 : q ((List.ofFn fun j => e (w833574 j)).prod w819849) ((List.ofFn fun j => e (w833574 j)).prod w819849) = 1

namespace w451715
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

def top : V := (List.ofFn fun j => G.e (w833574 j)).prod G.w819849
def a (j : Fin n) : V →L[ℂ] V := G.e (w833574 j)
def b (j : Fin n) : V →L[ℂ] V := G.e (w391106 (w833574 j))
def w136914 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def w037855 (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.w136914 (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.w037855 (Pi.single j 1)
def w107538 (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (w833574 j ∘L X) * G.a' j + G.e (w391106 (w833574 j) ∘L X) * G.b' j)
def w076561 (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (w833574 j ∘L v034485 X) * G.a' j
def w128196 (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (w391106 (w833574 j) ∘L v034485 X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : w427199 n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : w427199 n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : w427199 n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : w427199 n) : V →L[ℂ] V := v458770 n (G.T g)
def w138923 (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def w323049 (f : E n → V) (y : E n) : V := ∑ j, G.a j (w044465 j f y)
def w317159 (f : E n → V) (y : E n) : V := ∑ j, G.b j (v024928 j f y)
def w544493 (f : E n → V) (y : E n) : V := G.w323049 f y + G.w317159 f y

end w451715

def w155838 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : w451715 n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : w451715 n V), p n V G

def w613263 : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (w451715 n (Fin m → ℂ))

def w306521 : Prop := w155838 fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, w368574 A → G.Γ A G.top = (v511422 A).det • G.top ∧ A.det = ‖(v511422 A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.w136914 (A w) = G.w136914 w * G.Γ A) ∧ ∀ B g, w368574 B → pull (A ∘L B) g = pull B (pull A g)

def w451153 : Prop := w155838 fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.w136914 w + G.w136914 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.w037855 w + G.w037855 w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.w138923 (G.w136914 w) (G.w037855 w) ∧
    G.w136914 w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.w107538 X * G.e ξ - G.e ξ * G.w107538 X = G.e (ξ ∘L X)) ∧ (∀ X, G.w107538 X G.w819849 = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.w107538 X = G.w107538 X' * G.Γ A ∧
    (w368574 A → G.Γ A * G.w076561 X = G.w076561 X' * G.Γ A ∧ G.Γ A * G.w128196 X = G.w128196 X' * G.Γ A)) ∧
  G.N = -I • G.w107538 (w473444 n) ∧ G.h = G.w107538 (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, w654877 G.N (G.a j) 1 ∧ w654877 G.N (G.b j) (-1) ∧ w654877 G.N (G.a' j) (-1) ∧ w654877 G.N (G.b' j) 1 ∧
    w654877 G.h (G.a j) 1 ∧ w654877 G.h (G.b j) 1 ∧ w654877 G.h (G.a' j) (-1) ∧ w654877 G.h (G.b' j) (-1)) ∧
  G.w138923 G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, w654877 G.N (G.w076561 X) (-2) ∧ G.w138923 (G.w076561 X) (G.w128196 X) ∧
    -I • G.w107538 (w473444 n ∘L X - X ∘L w473444 n) = (2 : ℂ) • (G.w076561 X + G.w128196 X)

def w544336 : Prop := w155838 fun n _ _ _ _ G => ∀ g : w427199 n, g.PosDef → w880977 (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.w138923 (G.L g) (-G.L g) ∧ G.w138923 (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, w368574 A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def w671236 (g : w427199 n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def w175199 : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, w368574 A → A.det = ‖(v511422 A).det‖ ^ 2 ∧ (∀ w, A w = v511422 A *ᵥ w) ∧
    (∀ B, v511422 (A ∘L B) = v511422 A * v511422 B) ∧ (∀ X, v034485 (A ∘L X) = A ∘L v034485 X ∧ v034485 (X ∘L A) = v034485 X ∘L A) ∧ v034485 A = 0 ∧
    ∀ g : w427199 n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, w671236 (pull A g) w = w671236 g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : w427199 n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, w368574 A ∧ w368574 A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), v034485 (a • X + Y) = a • v034485 X + v034485 Y ∧ v034485 (v034485 X) = v034485 X

def w779446 : Prop := w155838 fun n _ _ _ _ G => ∀ g : w427199 n, g.PosDef → w409929 n (G.T g) ∧ G.w138923 (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def w938880 : Prop := w155838 fun n _ _ _ _ G => ∀ (g : w427199 n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, w671236 g (v034485 X w) ≤ c ^ 2 * w671236 g w) → ∀ u,
    (G.q (G.w076561 X u) (G.σ g (G.w076561 X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def w799279 : Prop := w155838 fun n _ _ _ _ G => w409929 n (G.N - G.h) ∧ w409929 n (G.N + G.h) ∧
  (∀ u, v780494 n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, v780494 n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → v780494 n 1 (G.N + G.h) u = u → u = G.w136914 (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.w136914 w G.top) = w j • G.top ∧ G.b' j (G.w136914 w G.top) = 0) ∧
  (∀ X, v780494 n 1 (G.N - G.h) (G.w076561 X G.top) = G.w076561 X G.top ∧ v780494 n 1 (G.N + G.h) (G.w076561 X G.top) = G.w076561 X G.top ∧
    (G.w076561 X G.top = 0 → v034485 X = 0)) ∧
  ∀ (g : w427199 n) w, G.L g (G.w136914 w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def w143577 : Prop := w155838 fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.w323049 f) y ∧ ContDiffAt ℝ ∞ (G.w317159 f) y ∧ G.w544493 (G.w544493 f) y = 0 ∧ G.w317159 (G.w317159 f) y = 0 ∧
  G.N (G.w544493 f y) - G.w544493 (fun z => G.N (f z)) y = G.w323049 f y - G.w317159 f y ∧
  G.N (G.w323049 f y) - G.w323049 (fun z => G.N (f z)) y = G.w323049 f y ∧
  G.N (G.w317159 f y) - G.w317159 (fun z => G.N (f z)) y = -G.w317159 f y ∧
  G.h (G.w544493 f y) - G.w544493 (fun z => G.h (f z)) y = G.w544493 f y ∧
  (∀ X, G.i X (G.w544493 f y) + G.w544493 (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.w544493 (fun z => φ z • f z) y = φ y • G.w544493 f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.w544493 (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.w544493 f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.w317159 (fun z => φ z • f z) y = φ y • G.w317159 f y + ∑ k, v024928 k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.w317159 (fun z => G.w136914 (W z) (f z)) y + G.w136914 (W y) (G.w317159 f y) = G.w076561 (fderiv ℝ W y) (f y) ∧
    G.w317159 (fun z => G.w076561 (fderiv ℝ W z) (f z)) y = G.w076561 (fderiv ℝ W y) (G.w317159 f y)

def w586196 : Prop := w155838 fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.w544493 (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.w544493 f (τ y))

def v359570 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def w079641 {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def w907717 : Prop := w155838 fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), v359570 K f → v359570 K' f' →
  ∫ y, G.q (G.w544493 f y) (f' y) = -∫ y, G.q (f y) (G.w544493 f' y)

def w559706 : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → v359570 K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → w079641 u ≤ (∫ z, m z ∂ν) * w079641 f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    v359570 (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure w163219 (κ : E n → ℝ) : Prop where
  test : v359570 (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  w645499 : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def w228493 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def w451715.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def w527398 : Prop := (∀ n, ∃ κ : E n → ℝ, w163219 κ) ∧ w155838 fun n V _ _ _ G => ∀ κ, w163219 κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), v359570 K f → v359570 (cthickening ε K) (w228493 κ ε f) ∧ v359570 (cthickening ε K) (G.hom κ ε f) ∧
    w079641 (w228493 κ ε f) ≤ w079641 f ∧ w079641 (G.hom κ ε f) ≤ C * ε * w079641 f ∧ v359570 K (G.w544493 f) ∧ G.w544493 (w228493 κ ε f) = w228493 κ ε (G.w544493 f) ∧
    w228493 κ ε f - f = G.w544493 (G.hom κ ε f) + G.hom κ ε (G.w544493 f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), v359570 K' f' → w228493 κ ε (c • f + f') = c • w228493 κ ε f + w228493 κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (w228493 κ ε f y) (f' y) = ∫ y, G.q (f y) (w228493 κ ε f' y)

def w535722 : Prop := w155838 fun n V _ _ _ G => ∀ κ : E n → ℝ, w163219 κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), v359570 K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), v359570 K f →
    w079641 (G.w544493 fun y => b y (w228493 κ ε f y) - w228493 κ ε (fun z => b z (f z)) y) ≤ C * w079641 f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), v359570 K f → w079641 (G.w544493 (w228493 κ ε f)) ≤ C * w079641 f ∧
    ∀ y, ‖w228493 κ ε f y‖ ≤ C * w079641 f ∧ ‖fderiv ℝ (w228493 κ ε f) y‖ ≤ C * w079641 f

def w210329 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖v024928 j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end w675311.w776185
