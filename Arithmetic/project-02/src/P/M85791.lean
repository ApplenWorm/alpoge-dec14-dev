module
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w344039 {D : w385141 k F} (hD : 2 * (w236986 k F : ℤ) + 1 ≤ D.degree) (P Q : v921748 k F) :
    (v750528 (D - v749107 P - v749107 Q) : ℤ) = v750528 D - 2 := by
  obtain ⟨ω, W, hW⟩ := w613443 (k := k) (F := F)
  have hC := hW.v599583
  have w000035 := hC.v957260.1
  have key : ∀ E : w385141 k F, 2 * (w236986 k F : ℤ) - 2 < E.degree →
      (v750528 E : ℤ) + w236986 k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : v750528 (W - E) = 0 := by
      rw [v750528, w947708 (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (v749107 P : w385141 k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (v749107 Q : w385141 k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - v749107 P - v749107 Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end w655421
