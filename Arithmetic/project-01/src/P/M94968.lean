import P.M42699

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def v272779 (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def w409929 (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (v272779 n)) = 0

def v780494 (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (v272779 n) k)

def w392085 (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, v780494 n j T

def v458770 (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • v780494 n k T

def w654877 (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure w880977 (L Λ h : A) : Prop where
  w921594 : L * Λ - Λ * L = h
  hL : w654877 h L 2
  hΛ : w654877 h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def w237326 : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def w580170 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, v780494 n k T' * X = X * v780494 n k T) ∧ v458770 n T' * X = X * v458770 n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (v780494 n k T) (v780494 n k T')) ∧ R (v458770 n T) (v458770 n T')) ∧
  (w409929 n T → (∀ j k, v780494 n j T * v780494 n k T = if j = k then v780494 n k T else 0) ∧ (∀ k, n < k → v780494 n k T = 0) ∧
    w392085 n (n + 1) T = 1 ∧ (∀ k, T * v780494 n k T = v272779 n k • v780494 n k T) ∧ v458770 n T * v458770 n T = 1 ∧
    (∀ k, v458770 n T * v780494 n k T = (-1 : ℂ) ^ k • v780494 n k T) ∧
    (∀ X, w654877 T X (-2) → v780494 n 0 T * X = 0 ∧ (∀ k, v780494 n (k + 1) T * X = X * v780494 n k T) ∧ v458770 n T * X = -(X * v458770 n T)) ∧
    (∀ X, w654877 T X 2 → X * v780494 n 0 T = 0 ∧ (∀ k, X * v780494 n (k + 1) T = v780494 n k T * X) ∧ v458770 n T * X = -(X * v458770 n T)) ∧
    (∀ l : List A, (∀ X ∈ l, w654877 T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = v272779 n k • v → (∀ j, j ≤ n → ρ (v780494 n j T) v = if j = k then v else 0) ∧ ρ (v458770 n T) v = (-1 : ℂ) ^ k • v

def w805717 : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), w880977 L Λ h → Commute L X →
  w654877 h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure w492574 {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  w779923 : ∀ t ∈ O, w409929 n (N t)
  wt : ∀ t ∈ O, ∀ v, w654877 (N t) (θ t v) (-2) ∧ w654877 (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure w836993 {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  w779923 : ∀ t ∈ O, w409929 n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, w654877 (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * v458770 n (N t) * U' t = star (U' s) * v458770 n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def w885145 {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def w418068 {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def w608761 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure w467075 (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  w779923 : ∀ t ∈ O, ∃ N, w409929 n N ∧ Nᴴ = N ∧ ∀ v, w654877 N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, w101243 (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, w608761 (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, w608761 (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive v893965 {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → v893965 θ 𝓗 s Ω
  | field (x) (v : B) : v893965 θ 𝓗 s x → v893965 θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : v893965 θ 𝓗 s x → v893965 θ 𝓗 s y → v893965 θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : w608761 f s → v893965 θ 𝓗 s x → v893965 θ 𝓗 s fun t => f t • x t

end Period

def w825295 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def w650347 : Prop := w825295 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), w492574 n O N θ θ' → ∀ k, ∀ s ∈ O,
    w885145 (fun t => w392085 n k (N t) - w392085 n k (N s) - ((1 - w392085 n k (N s)) * θ s (t - s) * w392085 n k (N s) +
      w392085 n k (N s) * θ' s (t - s) * (1 - w392085 n k (N s)))) s

def w120820 : Prop := w825295 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, w885145 (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def w688390 : Prop := w825295 fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), w836993 w885145 n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, w608761 (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * v780494 n 0 (N t) = v780494 n 0 (N s) * U' s * U t * v780494 n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def w071837 : Prop := w825295 fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), w492574 n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def w653380 : Prop := w825295 fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), w836993 w418068 n O N θ U U' →
    w467075 n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ w608761 (fun t => U t *ᵥ Ω t) s}

def w859573 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (w691563 : Set B)
    (w217599 : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (w715086 : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  w825295 fun B _ _ _ => ∀ n r O θ 𝓗, w467075 n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def w590136 : Prop := w859573 fun _ _ _ _ n r O θ 𝓗 => w467075 n r O θ (fun s => {x | v893965 θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪v821038 (θ t v), v821038 (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def w068017 : Prop := w859573 fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < w923969 (fun a => ev (x a (Φ t₀))) → v788731 (fun t => w923969 fun a => ev (x a (Φ t))) t₀ 0

def w839393 : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), w409929 n N →
  Nᴴ = N → w654877 N T (-2) → Orthonormal ℂ (fun a => v821038 (Y a)) → v821038 T ∈ Submodule.span ℂ (Set.range fun a => v821038 (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖v821038 T‖ ^ 2 / r) ≤ ∑ a, ‖v821038 (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def w223993 : Prop := w859573 fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < w923969 (fun a => v821038 (θ (Φ t₀) (ξ a t₀))) →
      v788731 (fun t => w923969 fun a => v821038 (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        v788731 (fun t => w923969 fun a => v821038 (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖v821038 (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def w292071 : Prop := w859573 fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖v821038 (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end w675311.w776185
