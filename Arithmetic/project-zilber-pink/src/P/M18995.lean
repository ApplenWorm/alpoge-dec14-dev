module

public import P.M61107
public import P.M17294
import P.M07370
import P.M37072

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w560388
open w075803

private theorem w375316 (h : w016441) (R : w913560) : Nonempty (v818032 w095491 R) := by
  obtain ⟨A⟩ := w811547 h.some
  obtain ⟨C, hC⟩ := (w378748 A).some.w988221
  obtain ⟨S, -, -, hS⟩ := w478078 _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem w060706 (h : w016441) : w291391 w095491 :=
  w138734 fun R _ => w375316 h R

end w357961.w560388
