module

public import P.M13618

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.Pair

open w920300.w047857

variable {Φ : Type} {r : ℕ}

def w211206 {m : ℕ} (v : v617641) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => w786356 (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end w920300.Pair
