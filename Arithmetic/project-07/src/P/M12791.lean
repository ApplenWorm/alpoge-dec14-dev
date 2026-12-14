module
public import P.M72369

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994
open w439130.V.w564828.v131027 (v485645 w110534)
open Fintype (card)
variable (G : ℕ → ℕ)

def w724765 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < v542752 w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ w542240 w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ v542752 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ v542752 w A * (w P.det * w R.det)

def w320410 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < v542752 w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * v542752 w (fun α => A α ∘ .inl) ≤
      w542240 w (G (card ι + card κ + card μ + card τ)) * v542752 w A

def w967133 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < v542752 w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * v542752 w (fun α => A α ∘ .inl) ^ 2 ≤
      w542240 w (G (card ι + card κ + card μ + card τ)) * v542752 w A ^ 2

def w425989 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < v542752 w A → 0 < v542752 w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    v542752 w A * v542752 w (fun α => A' α ∘ .inl) ≤
      w542240 w (G (card ι + card ι' + card κ + card κ' + card μ)) * (v542752 w A' * v542752 w fun α => A α ∘ .inl)

def w625208 : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ w440787 w y * a w ≤ w542240 (v485645 w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def w857359 : Prop := ∀ (X : w289150) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.v074912 g →
  X.w026923 g v → card κ ≤ X.s ∧ (∀ a f, w854558 g X.y f → w854558 (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, w854558 g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, w854558 (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, w854558 g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.w026923 (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def w224376 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.w131981 g (G g) J → X.w302273 g Φ → X.w026923 g v →
    (∀ w, 0 < X.w497895 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) ∧ w693344 v f ≠ 0 ∧
        X.w497895 E Φ v w = w440787 w (X.z.val (w693344 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k)) → w440787 w (X.z.val (w693344 v f)) ≤ X.w497895 E Φ v w) ∧
    (Function.support fun w => Real.log (X.w497895 E Φ v w)).Finite ∧ |X.w907786 E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.w026923 g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.w907786 E Φ v' = X.w907786 E Φ v

def w732250 {X X' : w289150} (ε : w289150.v938478 X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def w097669 : Prop := ∀ (X X' : w289150) (ε : w289150.v938478 X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w026923 g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.w026923 (g + 1) v' ∧ w732250 ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.w901989 g v → v116952 (Submodule.span X'.K (Set.range v')))

def w890630 : Prop := ∀ (X X' : w289150) (ε : w289150.v938478 X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.w131981 g (G g) J → X'.w131981 g' (G g') J → X.w302273 g Φ → X'.w302273 g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.w026923 g v → X'.w026923 g' v' → w732250 ε v v' → X.w481695 E Φ v ≤ X'.w481695 E Φ' v' + G g'

def w822673 : Prop := ∀ (X : w289150) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.v074912 g → X.w026923 g v → n ≤ g → (∀ i, w854558 g X.y (f i) ∧ w854558 g X.y (γ i)) →
  v116952 (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.w026923 (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    v116952 (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, w563317 f γ (b (.inl x)) = 0) ∧
    w563317 f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, w563317 f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => w563317 f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def w936845 : Prop := ∀ (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.w131981 g (G g) J →
  X.w302273 g Φ → X.w026923 g b → n ≤ g → (∀ i, w854558 g X.y (f₀ i) ∧ w854558 g X.y (γ₀ i)) → t ≠ 0 →
  v116952 (Submodule.span X.K (Set.range b)) → (∀ x, w563317 f₀ γ₀ (b (.inl x)) = 0) →
  w563317 f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, w563317 f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => w563317 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, w563317 f γ (b x) = w563317 f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.w806907 E w (f k) ∧ w854558 g X.y (γ k) ∧ w440787 w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.w907786 E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.w907786 E Φ b + G g

def w287332 : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, w440787 w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def w406620 : Prop := ∀ (X : w289150) (g : ℕ) (S : Finset X.K), X.v074912 g → w133511 g X.y S →
  ∃ Φ, X.w302273 (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def w538493 : Prop := ∀ G G', Lift G G' → w724765 G'
def w368494 : Prop := ∀ G G', Lift G G' → w724765 G →
  w320410 G' ∧ w967133 G' ∧ w425989 G'
def w955727 : Prop := w110534 → w625208
def w552939 : Prop := w306177 → ∀ G G', Lift G G' → v074912.v602443 G → v074912.w199437 G → w857359 G'
def w433469 : Prop := w110534 → w306177 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G →
  w857359 G → w224376 G'
def w147977 : Prop := w306177 → w850248.w469660 → w097669
def w985666 : Prop := w306177 → w850248.w469660 → w625208 → ∀ G G', Lift G G' →
  v074912.v602443 G → w857359 G → w224376 G → w425989 G → w890630 G'
def w496314 : Prop := w306177 → w476389 → w312441 → ∀ G G', Lift G G' →
  v074912.v602443 G → w857359 G → w822673 G'
def w864908 : Prop := w110534 → w625208 → w476389 → ∀ G G', Lift G G' → v074912.v602443 G →
  w189488 G → w857359 G → w224376 G → w320410 G → w967133 G → w936845 G'
def w568404 : Prop := w110534 → w287332
def w485187 : Prop := ∀ G, w890630 G → w316587 G
def w948294 : Prop := w110534 → w503090 → ∀ G G', Lift G G' → v074912.v602443 G → w857359 G →
  w224376 G → w870039 G'
def w859125 : Prop := w625587 → w097669 → w287332 → w406620 → ∀ G G₁ H G',
  w199544 G G₁ H G' → v074912.v602443 G → w332159 G → w189488 G → w857359 G → w224376 G →
  w822673 G → w890630 G → w936845 G → v258121 G₁ H → w286896 G G'

end w439130.V.w214750.v131027
