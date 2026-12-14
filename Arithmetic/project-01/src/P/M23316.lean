import P.M06476
import P.M39144
import P.M04378
import P.M44587

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w217432
noncomputable section
namespace w357067.K

theorem w286251 (e : w340002 →+* ℂ) : ∃ E : ℚ → w340002, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => w884367 e (w561525.w683075 t)
  exact ⟨E, hE⟩

end w357067.K

end
