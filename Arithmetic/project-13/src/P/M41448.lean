import P.M47063
import P.M83699

noncomputable section
namespace w439130.w906888
open NumberField Module v896959

def w697787 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + w836812 F

def w053831 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ w168457 m ≤ ∑ i ∈ s, w351061.ht (x i) + 2 * w697787 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ w168457 (y i) ≤ ∑ i ∈ s, w351061.ht (x i) + 2 * w697787 F

def w835894 : Prop := w890842 → w053831

end w439130.w906888
