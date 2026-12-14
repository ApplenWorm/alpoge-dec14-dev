module

public import P.M58821

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

structure w787681 (D : v873289 W) (η l : ℝ) (G : w583508 W j) where
  T : w860538 (w596133 W j) (w071100 G)
  Z : w052702 p T.N
  w955081 : ∀ d : v954643 p, d ≠ 0 → Z.F 1 d = T.low (w332852 G (Submodule.span (ZMod p) {d}))
  w296702 : ∀ φ, w736061 p φ → Z.H 1 φ = T.w779923.w392085 (w096572 D η l G φ)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}

namespace w787681

variable (O : w787681 D η l G)

abbrev w779923 (u : W.M.F) : O.T.N.F := O.T.w779923.w392085 u

abbrev G' (a : w617383 p j) : O.T.N.F := O.w779923 (G.up (j + 1) (w864189 a))

def w186092 (g : w234091 p j) (i : ℕ) : O.T.N.F := O.T.low fun d => w151294 G g ((Finset.range d).erase i)

end w787681

end w357961.w534253.w357961.w080701
