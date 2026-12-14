import P.M25068
import P.M48322

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}

def w304585 {A : Type} (r : A → v608917 p) : Matrix Unit A (v608917 p) := Matrix.of fun _ => r

def w109639 {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → w702044 p) : A → v608917 p :=
  ∑ l, Pi.single (k l) ((p : v608917 p) ^ c l * WittVector.teichmuller p (t l))

def w950122 (ξ : w672285 W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → w131897 → ZMod (p ^ n)) (V : N × L → w131897 → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → w702044 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (w304585 (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    w080701.w381257 Finset.univ fun l => ξ (Sum.elim Z V)
      (w304585 (Sum.elim (Pi.single (k l) ((p : v608917 p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def w471180 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ),
    w970193 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → w131897 → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → w702044 p) (j : Fin n),
      w369767 (fun ω α => Sum.elim Z V α ω) → w012146 (w304585 (w109639 k c t)) →
      dist (ξ Z (w304585 (w109639 k c t)) (Pi.single ((), j) 1))
          (w080701.w381257 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • w950122 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def w564667 : Prop := w327954 → w471180 → w401407 →
  w154204 fun S U lam m => w551071 S U lam m w359631 → w551071 S U lam m fun _ => True

end w439130.w906888.w565755
