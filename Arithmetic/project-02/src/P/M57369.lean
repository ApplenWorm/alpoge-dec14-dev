import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w013835 : w417940 := by
  intro T hV w513829 L _ S γ n hB hn
  have hC := T.w537204.w482450
  obtain ⟨hd, -, hgen, w965006, w357076, w114966, -⟩ := T.w537204.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => w114966 n 0 y (fun _ _ => rfl)
  have w252614 : ∀ β ∈ S.w076362, ∃ y ∈ S.w380327 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have w526626 : β ∈ S.v259673 := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (w357076 hB β w526626).2 hβ
    obtain ⟨-, w713276, -⟩ := w965006 β w526626 h2
    obtain ⟨y, hy, w573381⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using w713276) (by omega)
    exact ⟨y, hy, by rw [w573381 β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have w152787 : ∀ β ∈ S.v259673, ∃ y ∈ S.w380327 n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact w252614 β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have w825371 : S.w224517 β ∈ S.w076362 :=
        Finset.mem_filter.mpr ⟨S.w093545.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, w573381⟩ := w252614 _ w825371
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) w573381
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.w931005) ∈ S.v259673
  · exact w152787 _ hγ
  by_cases hpos : 0 < S.d j
  · exact (w513829 L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : w236986 L (S.K j) = 0 := (hB.1 j).2 h0
  have w107972 : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp w107972
  obtain ⟨w773064, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, w573381⟩ := w152787 _ w773064
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply w573381
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.v089108 hC (P.w919951 0)).mpr (P.w919951 1)
  have hR := (hC.w335429 L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : v211053 L (S.K i) := v964276 L (y i) + (n • (S.X i).K + n • S.w426872 i) with hD
  have w758293 : ∀ R : w877358 L (S.K i), D R = R.v121985 (y i) + (n * (S.X i).K R + n * S.w426872 i R) := by
    intro R
    simp [hD, v432712 hC.w907986 hy0]
  have w830977 : ∀ R : w877358 L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.w428718 hy0).mp (hR R)
    simp at this
    rw [w758293]
    linarith
  have w797783 : D.v957260 = 0 := by
    rw [hD, v211053.w763942, v211053.w763942, v211053.w276862, v211053.w276862,
      hC.w962636 L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.w426872 i).v957260 := rfl
    rw [v211053.w763942] at this
    rw [← mul_add, ← this, h0]
    ring
  have w655617 : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold v211053.v957260 Finsupp.sum at w797783
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => w830977 R).mp w797783 Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, w815993⟩ := hgen ⟨i, Q⟩
  have w034449 : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have w472461 : Q.v121985 (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.w633397 L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.w674486 hC.w633397 hg0]
    change Q.v121985 (y i) + n * Q.v121985 (S.gen ⟨i, Q⟩) = 0
    rw [w815993]
    rw [w758293] at w655617
    change Q.v121985 (y i) + n * ((S.X i).K Q + S.w426872 i Q) = 0
    linarith
  exact (Q.v385516 hC w034449 ((Q.w428718 w034449).mpr w472461.ge)).mpr w472461

end w439130.w893729.Loc
