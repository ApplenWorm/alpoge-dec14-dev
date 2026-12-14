module
public import P.M18644
public import P.M23717
public import P.M93186
public import P.M90152

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} (S : w911996 D)

def v558972 (ι : ℕ ↪ ℕ) (r : ℕ) : w131897 → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => w357546 ι (v663444 (l : ℕ) : w617383 p 0) ω

def v749107 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : v617641) : W.M.F :=
  w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)

end w920300.w047857.w204877
