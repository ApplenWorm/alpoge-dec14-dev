import Mathlib
import P.M57542
import P.M57132
import P.M59552

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open NumberField

theorem P.w386771 : v568754.w047994 := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.v546104 w hp hwp h1 hn,
    fun _ _ w795580 hwu => P.w567901 w hp hwp w795580 hwu⟩

theorem P.w720873 : v568754.w260135 := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := w260135 w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.w492276 : v568754.w645496 := fun _ _ _ w a b c =>
  ⟨by rw [P.w901199, max_comm 1 (w a), max_comm 1 (w b)], P.w073107 w _ _, P.w518222 w _ _,
    P.w376611 w _ _ _ (P.w420380 b), fun ha => P.w964349 w ha⟩

theorem P.w210218 : v568754.w844380 := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert w844380 D Λ a b c using 0

theorem P.w059784 : v568754.w420963 := fun _ _ _ _ _ _ _ _ Λ => w420963 Λ

theorem P.w645601 : v568754.w625609 := fun _ _ _ _ _ _ S τ x => w625609 S τ x

end w018216
