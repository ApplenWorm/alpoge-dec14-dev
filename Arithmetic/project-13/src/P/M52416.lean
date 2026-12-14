import P.M46731
import P.M07047

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099
open w357961 w357961.w075803 w903466

variable {A : v746865} {d : v622112 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def w889322 (S : w143928 d n) (Z : σ → v936915) (p m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ E, w395727 ((P : ℕ) ^ n) Z E p

abbrev w185028 (A : v746865) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → w131897 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def w852154 (S : w143928 d n) (w : w185028 A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : w354531), w369767 (fun ω α => E α ω) → g • w P E = w P fun α => w205776 g (E α)

def w674812 (S : w143928 d n) (Z : σ → v936915) (w : w185028 A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.w953472 m fun P => ∀ E, w395727 ((P : ℕ) ^ n) Z E p → dist (A.w420401 P y) (w P E) ≤ e

def w710721 (S : w143928 d n) (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  w674812 S Z (fun P E => S.ζ P E a) y e p m

def w915440 (S : w143928 d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * v376252 σ n S.κ x y * b y

def w113447 (S : w143928 d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(w915440 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def w858620 (S : w143928 d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.w967804) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.w392597 : ℝ) ^ 2)

end w439130.E.v208099
