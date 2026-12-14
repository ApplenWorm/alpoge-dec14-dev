module

public import P.M75410

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

def w939442 {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def w152791 {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 :=
  if j = o then i else if j < o then 1 else 0

def w308083 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 :=
  w939442 (o p.1) (t p.1) p.2

namespace w913560
variable (R : w913560)

def v721114 (Y : w453644) : Prop := ∀ ε > 0, R.w098372 Y fun i => Real.exp (ε * R.J i)

end w913560

namespace w678855
variable {R : w913560} (W : w678855 R)

def w907214 (o : Fin R.n) (t : ℝ≥0) (Z : w453644) : W.X :=
  W.K (fun _ : Unit => Z) fun p => w939442 o t p.2

def w816080 : Prop := ∀ (u u' : ℕ → ℕ) (ξ w005195 : ℝ≥0) (x z : W.X), (v921748.inf u).v364617 R → (v921748.inf u').v364617 R →
  ξ * (v921748.inf u).depth R = w005195 * (v921748.inf u').depth R →
  (v921748.inf u).depth R * W.w427330 _ x (W.ν (.inf u) (ξ • z)) =
    (v921748.inf u').depth R * W.w427330 _ x (W.ν (.inf u') (w005195 • z))

def Top (𝔭 : v921748) (w : W.X) : Prop := ∀ x, W.w427330 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def v977017 (𝔭 : v921748) (w Θ : W.X) : Prop :=
  ∀ x, W.w427330 𝔭 x (W.ν 𝔭 w) + w530770 x Θ ≤ W.w427330 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end w678855
end w357961.w075803
