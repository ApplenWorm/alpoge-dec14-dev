module

public import P.M59365
import P.M26028

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w788333

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w008348 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) (g : w328301)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, w904492.w327685 (y v) R) (hgy : ∀ v, w904492.w327685 (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (w348812 w858857 w557112 hap (fun v => g • y v) R hgy).v565840.v892529 p = g • (w348812 w858857 w557112 hap y R hy).v565840.v892529 p := by
  exact w904492.w052004 (w.A.act.hom g) (w.A.w610832 g Unit) (w348812 w858857 w557112 hap y R hy)
    (w348812 w858857 w557112 hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end w920300.w788333
