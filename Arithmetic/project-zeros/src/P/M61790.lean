module
public import P.M73815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w816737
open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

def w471044 {r n : ℕ} (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : w131897 → Fin (r + 1) → ZMod p :=
  fun ω α => w117678 p j (Z ω α)

def w795364 (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def w111431 (D : v873289 W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : w131897 → Fin (r + 1) → ZMod p) : v617641 → W.M.F
  | none => w381257 Finset.univ fun i => D.w173384 (w883580.v036057 p (γ (Fin.rev i))) fun ω => e ω i
  | some u => w381257 Finset.univ fun i => D.w173384 (w883580.v036057 p (γ i)) fun ω => w786356 (u : ZMod p) (e ω) i

end w920300.w047857.w816737
