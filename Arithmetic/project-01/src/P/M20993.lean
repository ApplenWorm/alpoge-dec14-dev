import P.M94968

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

structure w189363 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev v676901 (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace w189363
variable (P : w189363 S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := v458770 P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def w685942 : Module.End ℂ S := v676901 P.N * P.d - P.d * v676901 P.N
def v809484 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.w685942)
def w199037 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.w685942)
def d' : Module.End ℂ S := -(v676901 P.σ * P.d * v676901 P.σ)
def w610938 : Module.End ℂ S := -(v676901 P.σ * P.w199037 * v676901 P.σ)
def w277698 : Module.End ℂ S := -(v676901 P.σ * P.v809484 * v676901 P.σ)
def v784864 : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure w921563 : Prop where
  sl : w880977 P.L P.Λ P.h
  w098477 : Commute P.N P.L
  w559121 : Commute P.N P.Λ
  w779923 : w409929 P.n P.T
  w194572 : v393366 (v676901 P.N) (v676901 P.N)
  w075459 : v393366 (v676901 P.L) (v676901 P.Λ)
  sq : P.d * P.d = 0
  w449706 : Commute (v676901 P.L) P.d
  hd : w654877 (v676901 P.h) P.d 1
  w982008 : v676901 P.N * P.w685942 - P.w685942 * v676901 P.N = P.d
  w821576 : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure w921116 (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  w962438 : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.v784864, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def w652286 : Prop := P.w921563 ∧ ∃ J, P.w921116 J

def w280460 (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def w712746 : Submodule ℂ (Completion S) where
  carrier := {u | w280460 P.d u ∧ w280460 P.d' u}
  add_mem' := fun hu w573381 => ⟨fun s => by rw [inner_add_right, hu.1 s, w573381.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, w573381.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def w977758 (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def v668392 (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.v809484, P.w199037, P.w610938, P.w277698], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def w012146 {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.w712746

def w418408 (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, v676901 y = X * v676901 w + v676901 w * X

structure v991277 (P₀ : w189363 S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end w189363

open w189363

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def w127261 {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev w718061 {r : ℕ} (b : Fin r → Completion S) := w127261 b b

def v978183 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, w127261 b b₀ e' i j • b i)

def w192562 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : w189363 S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : w189363 S), p S P

def w085210 : Prop := w192562 fun _ _ _ P => P.w921563 → w156362 P.w199037 P.w277698 P.v809484 P.w610938 ∧ P.d = P.v809484 + P.w199037 ∧
  P.d' = P.w610938 + P.w277698 ∧ v393366 (v676901 P.σ) (v676901 P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.v784864 ∧ P.h ∈ P.v784864 ∧
  w654877 (v676901 P.N) P.v809484 1 ∧ w654877 (v676901 P.N) P.w199037 (-1) ∧ w654877 (v676901 P.h) P.v809484 1 ∧ w654877 (v676901 P.h) P.w199037 1 ∧
  Commute (v676901 P.L) P.v809484 ∧ Commute (v676901 P.L) P.w199037 ∧
  v676901 P.Λ * P.w199037 - P.w199037 * v676901 P.Λ = -I • P.w610938 ∧ v676901 P.Λ * P.v809484 - P.v809484 * v676901 P.Λ = I • P.w277698 ∧
  (∀ y ∈ P.v784864, ∃ y' ∈ P.v784864, v393366 (v676901 y) (v676901 y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.w199037 + P.w277698) u‖ ^ 2 = ‖P.w199037 u‖ ^ 2 + ‖P.w277698 u‖ ^ 2 ∧
    ‖(P.v809484 + P.w610938) u‖ ^ 2 = ‖P.v809484 u‖ ^ 2 + ‖P.w610938 u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.w199037 + P.w277698) u‖ ^ 2 ∧ ‖(P.v809484 + P.w610938) u‖ = ‖(P.w199037 + P.w277698) u‖

def w158429 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), v393366 X X → (∀ k, v393366 (v676901 (J k)) (v676901 (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, w280460 X u → w977758 X u 0

def v190684 : Prop := w192562 fun _ _ _ P => P.w652286 →
  (∀ u, (u ∈ P.w712746 ↔ P.v668392 u) ∧ (u ∈ P.w712746 ↔ w280460 (P.w199037 + P.w277698) u) ∧ (u ∈ P.w712746 ↔ w280460 (P.v809484 + P.w610938) u) ∧
    (u ∈ P.w712746 ↔ w280460 (P.d + P.d') u)) ∧ ∀ y ∈ P.v784864, ∀ u ∈ P.w712746, y.completion u ∈ P.w712746

def w573789 : Prop := w192562 fun S _ _ P => P.w652286 → FiniteDimensional ℂ P.w712746 ∧
  (∃ b : Fin (Module.finrank ℂ P.w712746) → Completion S, P.w012146 b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.w712746, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def w115054 : Prop := w192562 fun _ _ _ P => P.w652286 → ∀ a ∈ P.w712746ᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.v809484, P.w610938), (P.w199037, P.w277698)], w280460 X.2 a → ∃ u ∈ P.w712746ᗮ, w977758 X.1 u a

def w990077 : Prop := w192562 fun S _ _ P => P.w652286 → ∀ (r : ℕ) (b : Fin r → Completion S), P.w012146 b →
  r = Module.finrank ℂ P.w712746 ∧ w718061 b 1 = 1 ∧
  (∀ y ∈ P.v784864, (∀ x, w718061 b (y * x) = w718061 b y * w718061 b x ∧ w718061 b (x * y) = w718061 b x * w718061 b y) ∧
    ∀ u, co b (y.completion u) = w718061 b y *ᵥ co b u) ∧
  (∀ x x', v393366 (v676901 x) (v676901 x') → w718061 b x' = (w718061 b x)ᴴ) ∧ w409929 P.n (w718061 b P.T) ∧ w718061 b P.σ = v458770 P.n (w718061 b P.T) ∧
  w880977 (w718061 b P.L) (w718061 b P.Λ) (w718061 b P.h) ∧
  (∀ u, w142498 (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.w712746 → w142498 (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.w712746ᗮ)) ∧
  (∀ x β, w142498 (w718061 b x *ᵥ β) ≤ ‖x‖ ^ 2 * w142498 β) ∧
  (∀ X ∈ [P.d, P.v809484, P.w199037], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, w418408 X y → w718061 b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (v676901 x) X → X s = 0 → co b (x s : S) = w718061 b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.w712746

def w563667 (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : w189363 S) (w192411 : w189363 S₀) (_e : S →L[ℂ] S₀) (w985096 : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (w854629 : Fin r₀ → Completion S₀), Prop) : Prop :=
  w192562 fun S _ _ P => w192562 fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.w652286 → P₀.w652286 → P.v991277 P₀ e e' →
    P.w012146 b → P₀.w012146 b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def v652689 : Prop := w563667 fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ w127261 b₀ b e * w127261 b b₀ e' = 1 ∧
  w127261 b b₀ e' * w127261 b₀ b e = 1 ∧ (w127261 b b₀ e')ᴴ * w718061 b P.σ * w127261 b b₀ e' = w718061 b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = w127261 b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (w718061 b₀ P₀.σ * (w127261 b₀ b e * w718061 b y * w127261 b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * v978183 e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, w977758 P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.v784864, w977758 P₀.d ((v978183 e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (w418408 P₀.d (v978183 e e' P.L - P₀.L) → w127261 b₀ b e * w718061 b P.L * w127261 b b₀ e' = w718061 b₀ P₀.L ∧
    w127261 b₀ b e * w718061 b P.Λ * w127261 b b₀ e' = w718061 b₀ P₀.Λ)

def v687229 : Prop := w563667 fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => v978183 e e' P.N = P₀.N →
  w127261 b₀ b e * w718061 b P.N * w127261 b b₀ e' = w718061 b₀ P₀.N ∧
  (∀ x, Commute (v676901 x) P.w199037 → w127261 b₀ b e * w718061 b x * w127261 b b₀ e' = w718061 b₀ (v978183 e e' x)) ∧
  (∀ s : S, P.w199037 s = 0 → co b₀ (e s : _) = w127261 b₀ b e *ᵥ co b s) ∧
  (w418408 P₀.d (v978183 e e' P.L - P₀.L) → w127261 b b₀ e' = (w127261 b₀ b e)ᴴ)

structure w191493 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, w189363 (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : w189363 S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  w318853 : P₀.w652286
  pack : ∀ t ∈ O, (P t).w652286
  iso : ∀ t ∈ O, (P t).v991277 P₀ (e t) (e' t)
  cls : ∀ t ∈ O, w418408 P₀.d (v978183 (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => v978183 (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, w654877 (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, w885145 (fun t => v978183 (e t) (e' t) (P t).N - v978183 (e s) (e' s) (P s).N -
    (2 : ℂ) • v978183 (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def w057066 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (w691563 : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, w189363 (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (w192411 : w189363 S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (w985096 : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (w854629 : Fin r → Completion S₀), Prop) : Prop :=
  w825295 fun B _ _ _ => w192562 fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, w189363 (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    w191493 O P x x' P₀ e e' → (∀ t ∈ O, (P t).w012146 (b t)) → P₀.w012146 b₀ → p B O S P x S₀ P₀ e e' r b b₀

def w020563 : Prop := w057066 fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def w797542 : Prop := w057066 fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = w718061 (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    w836993 w418068 P₀.n O (fun t => w718061 (b t) (P t).T) θ (fun t => w127261 b₀ (b t) (e t)) fun t => w127261 (b t) b₀ (e' t)

end w675311.w776185
