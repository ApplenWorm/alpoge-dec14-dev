module
public import P.M61311

@[expose] public section

namespace w387988

open Finset

private theorem w814684 : w146245 0 := by
  intro F hF η _ δ hδ
  have hFc : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [hFc, h, map_zero, map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨(F.coeff 0).natAbs, 0, fun X _ a b _ => ?_⟩
  have w725415 : w384475 F (F.coeff 0).natAbs a b = 0 := by
    classical
    unfold w384475
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, -, w042980, hdvd⟩
    rw [hFc, MvPolynomial.eval_C] at hdvd
    have h1 : (p : ℤ) ∣ F.coeff 0 := (dvd_pow_self _ two_ne_zero).trans hdvd
    have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hc0
    rw [Int.natAbs_natCast] at h2
    omega
  rw [w725415, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

theorem w849200 : w093901 := by
  intro w424931 n
  induction n with
  | zero => exact w814684
  | succ n ih => exact w424931 n ih

end w387988
