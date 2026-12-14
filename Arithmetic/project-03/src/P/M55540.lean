module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

theorem w097086 : w404688 := by
  intro hT k K _ _ _ R x B hR L G V Q hL hQ ⟨U, hU⟩
  have hx : ∀ F : k[X], F ≠ 0 → aeval x F ≠ 0 := fun F hF h => hR.transcendental ⟨F, hF, h⟩
  rcases eq_or_ne Q 0 with rfl | w307765
  · obtain rfl : L = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun b hb => hQ b (hL b hb) (eval_zero)
    simp [w516687]
  have hP : aeval x (w854020 L) ≠ 0 :=
    hx _ (List.prod_ne_zero (by simp [X_sub_C_ne_zero]))
  have h1 : aeval x V * aeval x Q + aeval x (w854020 L) * aeval x U = 1 := by
    have h := congrArg (aeval x) hU
    simp only [map_sub, map_one, map_mul] at h
    linear_combination -h
  have hsplit : aeval x G / (aeval x (w854020 L) * aeval x Q) =
      aeval x (G * V) / aeval x (w854020 L) + aeval x (G * U) / aeval x Q := by
    rw [div_add_div _ _ hP (hx Q w307765), map_mul, map_mul]
    congr 1
    linear_combination -aeval x G * h1
  rw [hsplit, map_add, hT k K R x B hR L _ hL, hR.reg _ _ hQ, add_zero]

end w439130.w250134.v370472
