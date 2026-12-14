module

public import P.M27881
public import P.M02194

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

inductive v921748
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def v921748.u : v921748 → ℕ → ℕ | .fin u => u | .inf u => u
def v921748.v490912 : v921748 → v998482 | .fin u => w220534 u | .inf _ => 1
def v921748.v489398 : v921748 → w453644 → w453644 → w453644
  | .fin u, X, Y => X + w220534 u • Y
  | .inf u, X, Y => w220534 u • X + Y
noncomputable def v921748.depth (R : w913560) (𝔭 : v921748) : ℝ := R.v115716 fun i => Real.log (𝔭.u i)
def v921748.v364617 (R : w913560) (𝔭 : v921748) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.v860484 (w220534 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def v921748.w712102 (R : w913560) : v921748 → v921748 → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def v376252 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def v296260 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def w499190 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def w004246 {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, w499190 a' l ≤ w499190 a l ∧ w499190 a l ≤ w499190 a' l + 1 ∧ w499190 a (l + 1) ≤ w499190 a' l

structure w678855 (R : w913560) where
  X : Type
  [cone : w593988 X]
  [act : MulAction w675311 X]
  w497732 : ∀ (g : w675311) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  w953400 : ∀ (g : w675311) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  w446982 : ∀ (g : w675311) (x y : X), w530770 (g • x) (g • y) = w530770 x y
  D : X → ℝ
  w285291 : ∀ x, 0 ≤ D x
  w179796 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  w071747 : ∀ (g : w675311) x, D (g • x) = D x
  w518340 : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  w190437 : ∀ A x, clip A x ∈ bdd (2 * A)
  w092833 : ∀ A x, D (clip A x) ≤ D x
  w445673 : ∀ A x, w225675 (clip A x) ≤ w225675 x
  w477780 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  w664480 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → w453644) → (σ × Fin R.n → ℝ≥0) → X
  w147854 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644), (∀ α, ∃ z, R.v322820 (Z α) z) → R.w212643 Z →
    ∃ c : w420173 X (σ × Fin R.n) (v376252 σ R.n κ), c.comb = K Z
  w273594 : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → w453644) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.v322820 (Z α) z) → R.w212643 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  w802798 : ∀ {σ : Type} [Fintype σ] (Z : σ → w453644) (g : w675311) a, (∀ α, ∃ z, R.v322820 (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  w098475 : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → w453644) a, (∀ α, ∃ z, R.v322820 (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.w327375 (Z α) (Z' α)) → K Z a = K Z' a
  w941383 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644) (α γ : σ) (β χ : v998482) a, α ≠ γ →
    (∀ α, ∃ z, R.v322820 (Z α) z) → R.w212643 Z → R.v860484 β → R.v860484 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.v322820 (β • Z α + χ • Z γ) z) → (∀ l, w499190 (fun j => a (α, j)) l ≤ w499190 (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  w273746 : ∀ (Z : w453644) z (a : Fin R.n → ℝ≥0), R.v322820 Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ v296260 R.n κ a * R.v115716 z
  B : v921748 → Type
  [w734432 : ∀ 𝔭, MetricSpace (B 𝔭)]
  [w010438 : ∀ 𝔭, v767560 (B 𝔭)]
  [w158012 : ∀ 𝔭, MulAction w675311 (B 𝔭)]
  [w571457 : ∀ 𝔭, IsIsometricSMul w675311 (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  w427330 : ∀ 𝔭, X → B 𝔭 → ℝ
  w628312 : ∀ 𝔭 (g : w675311) x, 𝔭.v364617 R → ν 𝔭 (g • x) = g • ν 𝔭 x
  w623901 : ∀ 𝔭 x y, 𝔭.v364617 R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  w791263 : ∀ 𝔭 x, 𝔭.v364617 R → dist (ν 𝔭 x) (ν 𝔭 0) = w225675 x
  w144505 : ∀ 𝔭 x, 𝔭.v364617 R → v767560.w496661 (w427330 𝔭 x)
  w462505 : ∀ 𝔭 x, 𝔭.v364617 R → w427330 𝔭 x (ν 𝔭 0) = 0
  w110835 : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.v364617 R → w427330 𝔭 (t • x) p = t * w427330 𝔭 x p
  w588041 : ∀ 𝔭 (g : w675311) x p, 𝔭.v364617 R → w427330 𝔭 (g • x) (g • p) = w427330 𝔭 x p
  w200129 : ∀ 𝔭 x y p q, 𝔭.v364617 R → (w427330 𝔭 x p - w427330 𝔭 y p) - (w427330 𝔭 x q - w427330 𝔭 y q) ≤ dist x y * dist p q
  w908617 : ∀ 𝔭 x z, 𝔭.v364617 R → w530770 x z ≤ w427330 𝔭 x (ν 𝔭 z)
  w534185 : ∀ 𝔭 x p, 𝔭.v364617 R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + w225675 x ^ 2 - 2 * w427330 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → v921748) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).v364617 R) →
    Pairwise (fun a a' => (𝔭 a).w712102 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * w427330 _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * w427330 _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * w427330 _ (x ⊞ z) (p a)
  w093220 : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (v921748.fin fun i => ∏ P ∈ Ps i, P).v364617 R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] w678855.cone w678855.act w678855.w734432 w678855.w010438 w678855.w158012 w678855.w571457

namespace w678855
variable {R : w913560} (W : w678855 R)

def ζ (t : ℝ≥0) (Z : w453644) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def w020316 : ℝ := R.n * W.κ
def v811181 (𝔭 : v921748) (z x : W.X) : ℝ := W.w427330 𝔭 z (W.ν 𝔭 x) - w530770 x z
def v599355 (𝔭 : v921748) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.v811181 𝔭 z x = 0
def w451201 (𝔭 : v921748) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → w453644) z, R.v490046 Z z → (∀ α, z α ∈ 𝔖) → W.v599355 𝔭 (Set.range (W.K Z))
def v155653 (𝔭 : v921748) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644) z (α γ : σ) a, α ≠ γ → R.v490046 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.v490912 • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def w348885 (𝔭 : v921748) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.w300071 (z α)) ∧ ∀ α < r, W.v155653 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.v490912 i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def w767388 (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.w451201 (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → w453644) z, R.v490046 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.v599355 (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.v155653 (.fin P) 𝔖 w w'

structure v001272 where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (v921748.fin (u a)).v364617 R
  w821279 : Pairwise fun a a' => (v921748.fin (u a)).w712102 R (.fin (u a'))
  w495215 : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set w675311, w913560.w686907 H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  w197232 : ∀ a, (v921748.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def v001272.w464261 {W : w678855 R} (τ : W.v001272) (x : W.X) : ℝ :=
  ∑ a, (v921748.fin (τ.u a)).depth R * W.w427330 _ x (τ.pt a)
noncomputable def v001272.bound {W : w678855 R} (τ : W.v001272) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end w678855

structure w370565 (R : w913560) (a b c : ℕ → ℕ) extends w678855 R where
  w260479 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644) z (α γ : σ) w (𝔭 : v921748), α ≠ γ →
    R.v490046 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.v364617 R →
    w004246 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ w982633, R.v322820 (𝔭.v489398 (Z α) (Z γ)) w982633) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (w225675 (K Z w) ^ 2 - (v296260 R.n κ (fun j => w (α, j)) - v296260 R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * tow678855.w427330 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      tow678855.w767388 𝔖 P
  w343230 : ∀ (τ : tow678855.v001272) x, -D x + τ.w464261 x ≤ τ.bound * w225675 x
  S : X → X → X → ℝ
  w210876 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  w118274 : (ℕ → ℕ) → X → X → ℝ
  w992900 : X → X → ℝ
  w140549 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (v921748.fin u).v364617 R →
    (v921748.fin v').depth R = 0 → R.v860484 (w220534 v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    w118274 v y z = (v921748.fin u).depth R * tow678855.w427330 _ y (ν (.fin u) ((r : ℝ≥0) • z))
  w375343 : ∀ v y z, (v921748.fin v).depth R = 0 → R.v860484 (w220534 v) → w118274 v y z = 0
  w786942 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (v921748.inf u).v364617 R →
    R.v115716 (fun i => Real.log (c i / a i)) = ξ * (v921748.inf u).depth R →
    w992900 y z = (v921748.inf u).depth R * tow678855.w427330 _ y (ν (.inf u) (ξ • z))
  w166576 : ∀ v y z y' z', R.v860484 (w220534 v) → w118274 v y z - w118274 v y' z' ≤
    (v921748.fin v).depth R * (dist y y' * w225675 z + w225675 y' * dist z z')
  w803620 : ∀ (τ : tow678855.v001272) (A₀ A₁ : ℝ≥0) (z₀ z₁ w174531 y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → w174531 ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.w464261 y + w118274 a y z₀ + w118274 b y z₁ + w118274 c y w174531 + w992900 y z₀ ≤
      (v921748.fin c).depth R * (w225675 y * (S z₀ z₁ w174531 + w225675 y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.w464261 z₀) + (D z₁ - τ.w464261 z₁) + (D w174531 - τ.w464261 w174531)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  w413790 : ∀ (Z : Fin 2 → w453644) z, R.v490046 Z z → (∀ α, 0 < R.v115716 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (tow678855.ζ 1 (Z 0)) (tow678855.ζ 1 (Z 0 + Z 1)) (tow678855.ζ 1 (Z 1)) ^ 2))

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)

structure w194980 (R : w913560) where
  σ : Type
  [w324714 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [w616084 : DecidableEq ι]
  w683382 : σ → ι
  Z : σ → w453644
  z : σ → ℕ → ℝ
  t : ι → ℝ
  w162176 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => w683382 α = k).card ≤ 2
  w024166 : ∀ k, R.v490046 (fun α : {α // w683382 α = k} => Z α) fun α => z α
  w849682 : ∀ α, 0 < R.v115716 (z α)
  w405995 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.v860484 (w220534 (Q k)) ∧ (v921748.fin (Q k)).depth R < t k) →
    R.w733192 Z fun α => Q (w683382 α)
attribute [instance] w194980.w324714 w194980.fι w194980.w616084
noncomputable def w156585 (d : w194980 R) (x : W.X) : ℝ :=
  ∑ k, d.t k * w530770 x (W.K (fun α : {α // d.w683382 α = k} => d.Z α) fun p => top R.n 1 p.2)

end w370565

noncomputable def v874003 (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def w507849 (n r : ℕ) : ℝ := 3 * √(8 * v874003 n r + 4 * v874003 n r ^ 2)

end w357961.w075803
