module
public import P.M68380
public import P.M67277
public import P.M80681
public import P.M79912

@[expose] public section

noncomputable section
namespace w439130.w056610
open MvPolynomial w637777

theorem w297602 : w637777 := by
  intro G G' hL w080602 w694869 w695771
  refine ⟨fun w386317 => ?_, fun w386317 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, w083319⟩ := w974408 P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact w396809 hL w080602 w694869 w695771 w386317 g (w064691 P b) T m k N _ p _ hD
          (w461297 w083319 hB) (w539573 w083319 hF) hq' F y hy
      | exact w076184 hL w080602 w694869 w695771 w386317 g (w064691 P b) T m k N _ p _
          hD
          (w461297 w083319 hB) (w539573 w083319 hF) hq' F y hy

end w439130.w056610
