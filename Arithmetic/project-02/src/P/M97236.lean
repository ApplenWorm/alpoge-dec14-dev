module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

private lemma w162174 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K)
    (L : List k) : aeval x (w854020 L) = (L.map fun b => x - algebraMap k K b).prod := by
  simp [w854020, map_list_prod, Function.comp_def]

theorem w100770 : w815976 := by
  intro hconst k K _ _ _ R x B hR L G hL
  induction L generalizing G with
  | nil => simpa [w854020, w516687] using hR.reg G 1 (by simp)
  | cons b L ih =>
    have hxb : x - algebraMap k K b ≠ 0 :=
      sub_ne_zero.2 fun h => hR.transcendental (h ▸ isAlgebraic_algebraMap b)
    have hG : aeval x G = (x - algebraMap k K b) * aeval x (G /ₘ (X - C b)) +
        algebraMap k K (G.eval b) := by
      conv_lhs => rw [← modByMonic_add_div G (X - C b), modByMonic_X_sub_C_eq_C_eval]
      simp [add_comm]
    have hsplit : aeval x G / aeval x (w854020 (b :: L)) =
        aeval x (G /ₘ (X - C b)) / aeval x (w854020 L) +
          G.eval b • (aeval x (w854020 (b :: L)))⁻¹ := by
      rw [hG, add_div, Algebra.smul_def, ← div_eq_mul_inv, w162174, w162174,
        List.map_cons, List.prod_cons, mul_div_mul_left _ _ hxb]
    have w313712 := hconst k K R x B hR (b :: L) (List.cons_ne_nil _ _) hL
    rw [hsplit, map_add, map_smul, ih _ fun c hc => hL c (List.mem_cons_of_mem b hc),
      w162174, w313712]
    cases L with
    | nil => simp [w516687]
    | cons c L => simp [w516687]

end w439130.w250134.v370472
