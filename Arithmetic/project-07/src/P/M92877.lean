module

public import P.M82324

public section

namespace w387988

theorem w962213 : w926427 := by
  intro A _ p hp hcard
  let H := AddSubgroup.torsionBy A p
  let : Module (ZMod p) H := AddSubgroup.torsionBy.zmodModule
  have hH : Nat.card H = p ^ 2 := by
    rw [← hcard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.torsionBy.nsmul_iff)
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ hp.out.ne_zero)
  have : Module.Finite (ZMod p) H := Module.Finite.of_finite
  have hrank : Module.finrank (ZMod p) H = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := H)
    rw [hH, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  let b := Module.finBasisOfFinrankEq (ZMod p) H hrank
  refine ⟨H.subtype.comp b.equivFun.symm.toLinearMap.toAddMonoidHom,
    H.subtype_injective.comp b.equivFun.symm.injective, fun T hT ↦ ?_⟩
  exact ⟨b.equivFun ⟨T, AddSubgroup.torsionBy.nsmul_iff.mpr hT⟩, by simp⟩

end w387988
