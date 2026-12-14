import P.M82975
import P.M18120
set_option autoImplicit false

open MvPolynomial

namespace w341306

theorem w930927 : w711768 → w888585 := by
  intro w582664 n d L _ O F hF
  refine ⟨?_, fun a b m h x u v => (h x u v).imp fun j l => ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 m))).trans l,
    fun g a d3 m c lo lo' => w276988.both O d3 hF ((w582664 n L F).2.2.1 _ d hF) c g.inv_mul g.mul_inv m (fun x u v => (lo x u v).imp fun j l => ?_) fun x u v => (lo' x u v).imp fun j l => ?_⟩
  · rintro ⟨F₀, rfl, w942729⟩ x u ⟨i, v⟩
    refine by_contra fun c => ?_
    have e := w276988.v363833 O hF (fun i => ⟨x i, u i⟩) (fun j => not_le.1 fun l => c ⟨j, l⟩) i
    exact ((O.valuation_lt_one_iff ⟨x i, u i⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (congrFun (w942729 _ _ _ e.1 e.2) i))).ne v
  · rwa [← (w582664 n L _).2.2.2.2.2.2.2.1, (w582664 n L F).2.1, g.mul_inv, (w582664 n L F).1]
  · rwa [← (w582664 n L F).2.2.2.2.2.2.2.1]

end w341306
