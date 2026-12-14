module
public import P.M97562

@[expose] public section

namespace w439130.w611278.v276569

open Ideal

theorem w810154 : w369555 := by
  intro hquot hint k A _ _ _ _ _
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin d) k
  algebraize [g.toRingHom]
  have : Module.Finite P A := hfin
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have w254471 : ringKrullDim P = d := by simp [P, ringKrullDim_eq_zero_of_field]
  refine ⟨d, (hint P A hinj inferInstance).trans w254471, fun Q _ hQ => ?_⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set q := Q.under P
  have w041218 : q ≠ ⊥ := under_ne_bot P (Q.ne_bot_of_height_eq_one hQ)
  have hq : q.height = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hQ, height_eq_height_add_of_liesOver_of_hasGoingDown q Q]
      exact le_self_add
    · rw [Order.one_le_iff_ne_zero, Ne, height_eq_zero_iff_eq_bot]
      exact w041218
  obtain ⟨h, hh⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  have hdim := hint (P ⧸ q) (A ⧸ Q) algebraMap_quotient_injective inferInstance
  rw [hdim, hh, hquot k d h]
  · rintro rfl
    exact w041218 (by simpa using hh)
  · intro hu
    exact (show q.IsPrime from inferInstance).ne_top (hh.trans (span_singleton_eq_top.mpr hu))

end w439130.w611278.v276569
