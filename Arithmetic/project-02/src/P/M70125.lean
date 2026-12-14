import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem w045761 : w547733 := by
  intro hC L K _ _ _ _ X E hE w075212 P hP
  have hI := hC.w335429
  have hM := hC.w633397
  set D : v211053 L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : v211053.v957260 (Finsupp.single P (1 : ℤ) : v211053 L K) = 1 := by
    simp [v211053.v957260]
  have w549245 : (2 : ℤ) * w236986 L K ≤ D.v957260 := by
    rw [hD, v211053.w763942, v211053.w763942, v211053.w276862, hC.w350606 L K X, hs1]
    rw [v211053.w763942, hC.w350606 L K X] at w075212
    linarith
  have hnb := hC.w905596 L K D P w549245
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : w169090 L (D - Finsupp.single P 1) < w169090 L D := by
    refine lt_of_le_of_ne (w916034 hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra w713276
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm w713276), sub_zero]
  rw [hQP] at hQ
  have w190203 : q ≠ 0 := fun h => hQ (Or.inl h)
  have w501449 : P.v121985 q < -((D - Finsupp.single P 1 : v211053 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have w112245 := (P.w428718 w190203).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at w501449
  have w758293 : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.w768506 hC.w477299
  have w333658 := P.w211839 hC.w477299
  obtain ⟨hDz, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  have hw0 : (P.v901826 / X.D P.v901826) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero w333658 hDz)
  have w211540 : P.v121985 (q * (P.v901826 / X.D P.v901826) ^ 2) = 0 := by
    rw [hM L K P _ _ w190203 hw0, P.v182947 hM (div_ne_zero w333658 hDz), P.w620740 hM w333658 hDz, hz]
    push_cast
    omega
  have w573381 : P.val (q * (P.v901826 / X.D P.v901826) ^ 2) ≠ 0 :=
    (P.v385516 hC (mul_ne_zero w190203 hw0) (Or.inr w211540.ge)).2 w211540
  refine ⟨(P.val (q * (P.v901826 / X.D P.v901826) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.v210575 hC _ (Or.inr w211540.ge), inv_mul_cancel₀ w573381]

end w439130.w902588.w526801
