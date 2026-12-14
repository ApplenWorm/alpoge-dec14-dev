module

public import P.M53389
public import P.M13756

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} (S : w357961.w560388.w911996 D)

def w839212 (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → w131897 → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.v896483 S n b fun ω α => w026286 E i j (s : ZMod (p ^ n)) α ω

def w072395 (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def w400455 (w139207 T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * w139207 ^ 2 * T ^ 4 * (1 + k ^ 2 * w176568 (8 * card * τ) (3 * T ^ 2))

end w883580
