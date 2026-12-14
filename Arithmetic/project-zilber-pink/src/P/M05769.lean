import P.M78562

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def w176423 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def w019550 {A : Type} (t : v608917 p) (w : Matrix Bool A (v608917 p)) : Matrix Bool A (v608917 p) :=
  w771942 (fun _ : Unit => false) (fun _ => true) t w

end w439130.w906888.w565755.w569116
