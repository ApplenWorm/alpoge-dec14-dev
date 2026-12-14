module

public import P.M15952

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w691392 (T : ∀ l : Λ, v501792 D n η l) (a : Λ × Fin n → ℝ≥0) : w583508 W n := fun E =>
  w381257 Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def w647302 (D : v873289 W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : w583508 W n :=
  w901719 D n fun _ => 1 - ∑ l ∈ Λ, w609296 η l

end w357961.w534253.w357961.w080701
