module

public import P.M11855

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

def w251783 (G : w583508 W j) (g : w234091 p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  w381257 (Finset.range d) fun l => if l ∈ s then w419586 G (w864189 (v099498 g l)) else G.up (j + 1) (w864189 (v099498 g l))

def v976633 (g : w234091 p j) (s : Finset ℕ) (d : ℕ) (w053045 : Submodule (ZMod p) (v954643 p)) : Prop :=
  w666990.w231743 g d ∧ s ⊆ Finset.range d ∧ w053045 = Submodule.span (ZMod p) ((fun l => w135277 (v099498 g l)) '' s)

open Classical in
def w332852 (G : w583508 W j) (w053045 : Submodule (ZMod p) (v954643 p)) (d : ℕ) : W.M.F :=
  if h : ∃ w648733 : w234091 p j × Finset ℕ, v976633 w648733.1 w648733.2 d w053045 then w251783 G h.choose.1 h.choose.2 d else 0

def w691908 (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (v954643 p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def w385731 (G : w583508 W j) (d : ℕ) : W.M.F := w332852 G (w691908 p d) d

def w100423 (D : v873289 W) (η l : ℝ) (g : w234091 p j) (d : ℕ) : W.M.F :=
  w381257 (Finset.range d) (fun i => w686899 D η l j (w864189 (v099498 g i))) ⊞₂ w457746 W (w490805 (p ^ (j + 1)) w509575 d)

def w135317 (D : v873289 W) (η l : ℝ) (G : w583508 W j) (g : w234091 p j) (φ : w042895 p) (d : ℕ) : W.M.F :=
  w332852 G (LinearMap.ker φ ⊓ w691908 p d) d ⊞₂ w100423 D η l g d

open Classical in
def w096572 (D : v873289 W) (η l : ℝ) (G : w583508 W j) (φ : w042895 p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then w135317 D η l G 1 φ h.choose else 0

end w357961.w534253.w357961.w080701
