module
public import P.M29572
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

noncomputable section
namespace w439130.w979832.w569116
open Polynomial

namespace w336904

theorem w422396 (G : ℚ[X][X]) :
    MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X]) (w987627 G) = G := by
  unfold w987627
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom
    (MvPolynomial.X 1)
  have hC : ((MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) = Polynomial.C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h hC
  rw [h, hC]
  simp

theorem w452073 {G : ℚ[X][X]} (hG : G ≠ 0) : w987627 G ≠ 0 := by
  intro h
  apply hG
  rw [← w422396 G, h, map_zero]

theorem w288060 : ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

end w336904

open w336904 in
theorem w485049 : w336904 := by
  intro G hG
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (w452073 hG))
  rw [w288060] at h
  generalize ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {w987627 G}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

end w439130.w979832.w569116
