import P.M32657
import P.M40362

set_option autoImplicit false
namespace w803620.w897264
theorem w401430 : w803620.w357598 := by
  refine ⟨fun k F L _ _ _ _ _ _ _ _ K _ _ j fg hg fr => ?_, fun k K _ _ _ _ fg F _ _ => ?_⟩
  · obtain ⟨σ, _, z, hz⟩ := w163539 fg
    have w465623 := w774972 j hz fr.1 fr.2
    exact ⟨w281695 hg j hz w465623 fr.1, fun ι ψ h => v341924 hg j hz w465623 h, fun F' L' _ _ _ _ _ _ j' s fr' => v584265 hg j hz w465623 fr.1 j' s (w774972 j' hz fr'.1 fr'.2)⟩
  · obtain ⟨σ, _, z, hz⟩ := w163539 fg
    exact w758238 hz F
end w803620.w897264
