import P.M47644
import P.M84298

noncomputable section
namespace w439130.w906888.w042895
open w439130.w000119 w439130.w000119.v692232

def w157132 (B : ℕ → ℕ) : ℕ → ℕ := w096240 (E.w295084 (E.w305122 B))

def w694969 (B : ℕ → ℕ) (q n : ℕ) : ℕ := w242830 B (w697493 q) (w671148 q) (w634447 q) q n

def v071705 (B : ℕ → ℕ) (n : ℕ) : ℕ := w694969 (w157132 B) 3 (n + 1)

def w547524 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * v071705 B n * (v071705 B n).factorial

end w439130.w906888.w042895
