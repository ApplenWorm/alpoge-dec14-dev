import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w298478 : w565801 := by
  intro cl hK k F _ _ _ _ X E T M u t hu w795580
  have hM := cl.w633397
  have hA := cl.w252861
  have hP1 : ∀ P : w877358 k F, P.v121985 P.v901826 = 1 := fun P => P.w768506 cl.w477299
  have hP0 : ∀ P : w877358 k F, P.v901826 ≠ 0 := fun P => P.w211839 cl.w477299
  set w558391 : v211053 k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with w588167
  have w394911 : ∀ Q, w558391 Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [w588167, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have w802968 : w558391.v957260 = ∑ Q ∈ T, (M Q : ℤ) := by
    show w456205 (k := k) (F := F) w558391 = _
    rw [w588167, map_sum]
    exact Finset.sum_congr rfl fun Q _ => w221478 Q _
  have w745764 : 2 * (w236986 k F : ℤ) - 2 < (E - w558391).v957260 := by
    rw [w670036, w802968]
    exact_mod_cast w795580
  have w537204 := ((hK k F X).2 (E - w558391)).2.2.2.2.2.2 w745764
  let c : w877358 k F → ℤ → k := fun P i => t P i.toNat
  let poly : w877358 k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.v901826 ^ i
  choose w568150 w908944 w736796 using fun P => w537204 P (poly P / u P)
  have w724196 : ∀ P : w877358 k F, P.v494659 1 (poly P) := by
    intro P
    show P.v494659 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.v901826 ^ i)
    refine P.w479887 hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.v494659 i (P.v901826 ^ i) := Or.inr (by rw [P.w674486 hM (hP0 P), hP1 P, mul_one])
    have h2 := P.w058150 hM (P.w133803 cl.w041664 (c P i)) hz
    rw [zero_add] at h2
    exact P.w826404 hi1 h2
  have w035850 : ∀ P ∈ T, w568150 P ∈ w169090 k E := by
    intro P hP
    rw [cl.w335429]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.v494659 (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.v494659 (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.w926864 hM (hu Q hP).1, (hu Q hP).2])
        have := Q.w058150 hM (w724196 Q) hinv
        exact Q.w826404 (by omega) this
      have h1 : Q.v494659 (-E Q) (w568150 Q - poly Q / u Q) :=
        Q.w826404 (by rw [Finsupp.sub_apply, w394911]; split_ifs <;> omega) (w908944 Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.w826404 (by rw [Finsupp.sub_apply, w394911]; split_ifs <;> omega) (w736796 P Q hQ)
  refine ⟨∑ P ∈ T, w568150 P, Submodule.sum_mem _ w035850, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have w432594 : (E - w558391) P = E P - M P := by rw [Finsupp.sub_apply, w394911, if_pos hP]
  have hu' : P.v494659 (E P + 1) (u P) := Or.inr huo.ge
  have w220781 : P.v494659 (M P + 1) ((∑ Q ∈ T, w568150 Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, w568150 Q) * u P - poly P =
        (w568150 P - poly P / u P) * u P + (∑ Q ∈ T.erase P, w568150 Q) * u P := by
      rw [← Finset.add_sum_erase T w568150 hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.w058150 hM (w908944 P) hu'
      rw [w432594] at this
      exact P.w826404 (by omega) this
    · have hs : P.v494659 (-(E - w558391) P) (∑ Q ∈ T.erase P, w568150 Q) :=
        P.w479887 hA _ _ _ fun Q hQ => w736796 Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.w058150 hM hs hu'
      rw [w432594] at this
      exact P.w826404 (by omega) this
  have hg : P.v494659 0 (((∑ Q ∈ T, w568150 Q) * u P - poly P) * P.v901826 ^ (-((M P : ℤ) + 1))) := by
    have hz : P.v494659 (-((M P : ℤ) + 1)) (P.v901826 ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.w674486 hM (hP0 P), hP1 P, mul_one])
    have := P.w058150 hM w220781 hz
    simpa using this
  have heq : (∑ Q ∈ T, w568150 Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.v901826 ^ i) +
      P.v901826 ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, w568150 Q) * u P - poly P) * P.v901826 ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.w368870 k F P P.v901826 _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end w439130.w902588.v878938
