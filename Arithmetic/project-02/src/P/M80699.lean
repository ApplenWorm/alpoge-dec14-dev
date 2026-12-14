module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

theorem w787281 : w322745 := by
  intro hb
  refine ⟨fun k A _ _ _ F L G n hL hG => ?_, fun A A' _ _ f L G => ?_⟩
  · induction L generalizing G with
    | nil => exact zero_mem _
    | cons b L ih =>
      have hb₁ : b ∈ F.level 1 := hL b List.mem_cons_self
      cases L with
      | nil => exact (hb k A F).2.2.2.1 n b G hb₁ hG
      | cons c L =>
        rw [w516687]
        exact ih _ (fun d hd => hL d (List.mem_cons_of_mem b hd))
          ((hb k A F).2.2.2.2 n b G hb₁ hG)
  · induction L generalizing G with
    | nil => simp [w516687]
    | cons b L ih =>
      cases L with
      | nil => simp [w516687, eval_map, eval₂_at_apply]
      | cons c L =>
        rw [w516687, ih]
        simp only [List.map_cons, w516687, map_divByMonic f (monic_X_sub_C b),
          Polynomial.map_sub, map_X, map_C]

end w439130.w250134.v370472
