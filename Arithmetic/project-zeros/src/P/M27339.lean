module

public import P.M13825
public import P.M79771
public import P.M96901
public import P.M10205
public import P.M77502
public import P.M71855

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

theorem w994856 (C : w039973) (Z : w525525 C.F) :
    ∃ Δ, w988133 w142571.v887503 (w445076 Z.F) Δ := by
  refine w903411 _ fun I E P hP => w872582 I E _ (Z.w081485 I E)
    (Z.w084032 I E) P hP (w138705 C Z I E) (fun ℓ h => ?_) (w017852 C Z P hP)
  rw [w598168 C (hP ℓ h)]
  let Φ := w765970 C (hP ℓ h) Z I E
  exact ⟨⟨Φ.w831427, Φ.w306512, Φ.w295186 (hP ℓ h).ne_zero fun p hp _ _ T hT =>
    w599033 C (hP ℓ h) p hp T hT, Φ.w841094, Φ.w104765, Φ.w141163, Φ.w213170 Z⟩,
    Φ.w011492, Φ.w099710⟩

theorem v452872 (C : w039973) : w016441 := by
  obtain ⟨Z⟩ := w786512 C.F (C.w475112 _ C.mem)
  obtain ⟨Δ, hΔ⟩ := w994856 C Z
  exact ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

end w357961.v174784
