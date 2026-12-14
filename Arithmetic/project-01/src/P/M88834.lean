import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M77920
import P.M39144
import P.M57335

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

section
variable {Ω : Type} [Field Ω] (e : w340002 →+* Ω)

theorem w604814 (g r l : ℕ) (F : List ℕ → Ω) :
    ∑ m : Fin l → w529675 (Fin g) r, F (List.ofFn fun j => w899098 g r (m j)) =
      ((List.range ((r ^ g * r ^ g) ^ l)).map fun j =>
        F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g))).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range
    (fun j => F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g)))]
  refine Fintype.sum_equiv (((Equiv.refl _).arrowCongr (w899098 g r)).trans finFunctionFinEquiv) _ _
    fun m => congrArg F (List.ext_getElem (by simp) fun i a _ => ?_)
  have a' : i < l := by simpa using a
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [← finFunctionFinEquiv_symm_apply_val _ (⟨i, a'⟩ : Fin l)]
  simp

end

end w357067.K

end
