import P.M82723

namespace v790910

open NumberField w217432
variable {K : w870640}

def v200799.v989340 {w : w793557 K} (E : v200799 w) : Subgroup (v419327 K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev v200799.w521768 {w : w793557 K} (E : v200799 w) (g : v419327 K) : Prop := w963085 E.e 1 g.1

variable [NumberField K]
end v790910
