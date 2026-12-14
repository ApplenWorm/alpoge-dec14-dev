import P.M94441

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

def w466821 (g : w354531) : w131897 ≃ᵐ w131897 where
  toEquiv := g.1.symm
  measurable_toFun := w194019 g⁻¹
  measurable_invFun := w194019 g

theorem w675462 : w088056 := by
  intro σ _ Z Z' π g _ _ h
  have hP : w682678.map (w466821 g) = w682678 := w376822 g⁻¹
  have hs : {ω | ∃ α, w060389 g Z α ω ≠ w060389 g Z' α ω} =
      (w466821 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : w682678.real ((w466821 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      w682678.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (w466821 g).map_apply, hP]
  unfold w932892 v780494 at h ⊢
  rw [hs, he]
  exact h

end w439130.E.v973332
