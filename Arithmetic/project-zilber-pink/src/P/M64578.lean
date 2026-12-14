import P.M84160

open Filter Topology
open scoped NNReal
noncomputable section
namespace w439130.w906888.w731238
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.E.w497490 w439130.w906888
open w357961.w080701 (w630197)

section w775258
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def w607381 (dep : ι → ℕ) (y : ι → v608917 p) : Matrix (G.w536022 dep) (G.w536022 dep) (v608917 p) :=
  Matrix.of (G.v099498 dep y fun a => Pi.single a 1)

def w515384 (dep : ι → ℕ) : G.w536022 dep → G.w536022 dep → v608917 p := fun a => Pi.single a 1
end w775258

def w730476 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → v608917 p) (w : G.w536022 dep → A → v608917 p),
    w012146 (w607381 dep y) ∧ Matrix.of (G.v099498 dep y w) = w607381 dep y * Matrix.of w

def w229659 : Prop := ∀ {α L : Type} [w694147 L] (x : w689164 α) (f : α → w560912 L) (b : α → ℝ),
  Tendsto (fun ε => w919496.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (w919496.val (x.eval fun a => (f a).step (b a))))

def w227882 : Prop := ∀ {α L : Type} [w694147 L] (x : w689164 α) (f g : α → w560912 L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, w919496.val (Θ u) = w919496.val u) ∧
    x.v783589 fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  w919496.val (x.eval fun a => (f a).step (b a)) = w919496.val (x.eval fun a => (g a).step (b a))

def w885417 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n)
  (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → w131897 → ZMod (p ^ n)) (w : G.w536022 dep → A → v608917 p) (σ : ℝ) (x : w689164 (G.v995607 dep (ι → v608917 p))),
    w565755 ζ ξ κ l → w369767 (fun ω α => Z α ω) → w012146 (Matrix.of w) →
    ∃ E : G.w536022 dep → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) ∧
      w919496.val (x.eval (w130487 ξ Z w σ)) = w919496.val (x.eval (w130487 ξ E (w515384 dep) σ))

def w084748 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n)
  (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.w536022 dep → w131897 → ZMod (p ^ n)) (σ : ℝ) (x : w689164 (G.v995607 dep (ι → v608917 p))),
    w565755 ζ ξ κ l → w369767 (fun ω α => E α ω) → w369767 (fun ω α => E' α ω) →
    w919496.val (x.eval (w130487 ξ E (w515384 dep) σ)) = w919496.val (x.eval (w130487 ξ E' (w515384 dep) σ))

end w439130.w906888.w731238
