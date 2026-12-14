import P.M63412

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}

def w202788 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (v296260 n κ (fun j => a (top β, j)) - v296260 n κ fun j => a (bot β, j))

def w371196 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p),
    w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    (∀ β, w004246 (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : v608917 p))) →
    k * w225675 (ξ Z w a) ^ 2 - w202788 κ top bot a ≤
      w530770 (v568159 p (fun v => w910115 (N v : ZMod p)) (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) (w356867 s))
        (ξ Z (w771942 top bot s w) a)

structure w253808 (ξ : w672285 W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : v608917 p)
    (a b : σ × Fin n → ℝ≥0) (c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M) : Prop where
  fin : c.w106031
  fib : c.v892529 (w356867 s) = ξ Z (w771942 top bot s w) b
  w630204 : ∀ᶠ t in cofinite, c.v892529 (t : w080701.w702044 p) = ξ Z (w771942 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, w530770 (ξ Z (w771942 top bot (N v : v608917 p) w) a) (ξ Z (w771942 top bot (N v : v608917 p) w) b) -
      w202788 κ top bot b ≤ ∑ v, c.v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot (N v : v608917 p) w) a) - c.v201174

def w429475 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p),
    w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    (∀ β, w004246 (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : v608917 p))) → ∃ c, w253808 ξ κ Z w top bot N s a a c

def w470101 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : v608917 p) (w : Matrix σ A (v608917 p)) : Matrix σ A (v608917 p) :=
  w771942 (fun _ : Unit => α) (fun _ => γ) t w

structure w718939 (ξ : w672285 W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (w080701.w702044 p))
    (c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M) : Prop where
  fin : c.w106031
  dg : c.v201174 ≤ v296260 n κ (fun j => e (α, j)) - v296260 n κ fun j => e (γ, j)
  fib : ∃ B : Finset (w080701.w702044 p), Disjoint B F ∧ ∀ t : w080701.w702044 p, t ∉ B → ∀ t' : v608917 p, t'.coeff 0 = t →
    c.v892529 (t : w080701.w702044 p) = ξ Z (w470101 α γ t' w) e ∧
      w225675 (ξ Z w e) ^ 2 ≤ c.v748064 (t : w080701.w702044 p) (ξ Z (w470101 α γ t' w) e)

def w842399 {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end w439130.w906888.w565755.w569116
