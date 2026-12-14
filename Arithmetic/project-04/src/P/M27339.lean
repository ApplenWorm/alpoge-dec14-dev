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

theorem w994856 (C : w039973) (Z : w525525 C.F) : ∃ Δ, w988133 w142571.v887503 (w445076 Z.F) Δ := by
  refine w903411 _ fun I E P hP => ?_
  refine w872582 I E _ (Z.w081485 I E) (Z.w084032 I E) P hP (w138705 C Z I E) (fun ℓ hℓ => ?_)
    (w017852 C Z P hP)
  have hp := hP ℓ hℓ
  rw [w598168 C hp Z]
  set Φ := w765970 C hp Z I E
  exact ⟨⟨Φ.w831427, Φ.w306512, Φ.w295186 hp.ne_zero (w599033 C hp), Φ.w841094, Φ.w104765, Φ.w141163,
    Φ.w213170 Z⟩, Φ.w011492, Φ.w099710⟩

theorem w666273 (C : w039973) (Z : w525525 C.F) : w016441 :=
  let ⟨Δ, hΔ⟩ := w994856 C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem v452872 (C : w039973) : w016441 :=
  let ⟨Z⟩ := w786512 C.F (C.w475112 _ C.mem)
  w666273 C Z

end w357961.v174784
