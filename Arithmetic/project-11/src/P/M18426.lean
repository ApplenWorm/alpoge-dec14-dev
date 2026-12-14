import P.M32193

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def w505523 (S : w361980 d n) (Z : σ → w226370) (p m : ℝ) : Prop :=
  S.w992336 m fun P => ∃ E, w239044 ((P : ℕ) ^ n) Z E p

abbrev w636742 (A : v746865) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → w131897 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def w644071 (S : w361980 d n) (w : w636742 A n σ) : Prop :=
  ∀ P ∈ S.w473136, ∀ E (g : w354531), w369767 (fun ω α => E α ω) → g • w P E = w P fun α => w205776 g (E α)

def w122264 (S : w361980 d n) (Z : σ → w226370) (w : w636742 A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.w992336 m fun P => ∀ E, w239044 ((P : ℕ) ^ n) Z E p → dist (A.w420401 P y) (w P E) ≤ e

def w660772 (S : w361980 d n) (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  w122264 S Z (fun P E => S.w515110 P E a) y e p m

def w028521 (S : w361980 d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * v376252 σ n S.κ x y * b y

def w530450 (S : w361980 d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(w028521 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def w340560 (S : w361980 d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.w355152) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.w192396) +
    Fintype.card (σ × Fin n) * (2 * S.w888671 * (S.w128037 : ℝ) ^ 2)

end w403962.w982958
