import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w742119 : w656768 := by
  intro hA hH L K _ _ _ _ φ hφ Q hQ
  have it : ∀ (n : ℕ) P, v089970 (φ ^ n) P = (v089970 φ)^[n] P := fun n P => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl
  have p0 : 0 < w443008 φ Q := Function.IsPeriodicPt.minimalPeriod_pos hφ.orderOf_pos
    ((it _ Q).symm.trans (by rw [pow_orderOf_eq_one]; rfl))
  have hψ := hφ.pow (n := w443008 φ Q)
  have m1 : orderOf (φ ^ w443008 φ Q) ≠ 1 := fun h => pow_ne_one_of_lt_orderOf p0.ne' hQ (orderOf_eq_one_iff.1 h)
  have m0 := hψ.orderOf_pos
  have key : ∀ T : Finset (w877358 L K), (∀ P ∈ T, (v089970 φ)^[w443008 φ Q] P = P) → T.card ≤ 2 * w236986 L K + 2 := fun T hT => by
    obtain ⟨h, Z, w617143, w020316⟩ := hH L K _ hψ
    have one : ∀ P ∈ T, w443008 (φ ^ w443008 φ Q) P = 1 := fun P hP =>
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 ((it _ P).trans (hT P hP))
    have h1 := sum_le_sum_of_subset_of_nonneg (show T ⊆ Z from fun P hP => (w617143 P).2 (one P hP ▸ m1.symm))
      (f := fun P => ((orderOf (φ ^ w443008 φ Q) / w443008 (φ ^ w443008 φ Q) P : ℕ) : ℤ) - 1) fun P _ _ => by
        have pp : Function.IsPeriodicPt (v089970 (φ ^ w443008 φ Q)) (orderOf (φ ^ w443008 φ Q)) P := by
          rw [Function.IsPeriodicPt, show v089970 (φ ^ w443008 φ Q) = _ from funext (it _), ← Function.iterate_mul]
          exact (it _ P).symm.trans (by rw [pow_mul, pow_orderOf_eq_one]; rfl)
        have := Nat.div_pos (pp.minimalPeriod_le m0) (pp.minimalPeriod_pos m0)
        exact sub_nonneg.2 (by exact_mod_cast this)
    rw [sum_congr rfl fun P hP => by rw [one P hP, Nat.div_one], sum_const, nsmul_eq_mul] at h1
    generalize orderOf (φ ^ w443008 φ Q) = m at *
    by_contra hc
    have h2 := mul_le_mul_of_nonneg_right (by omega : 2 * (w236986 L K : ℤ) + 3 ≤ T.card) (by omega : (0 : ℤ) ≤ m - 1)
    have h3 := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg h)
    have h4 := mul_nonneg (Int.natCast_nonneg (w236986 L K)) (by omega : (0 : ℤ) ≤ m - 2)
    linarith [(by omega : (2 : ℤ) ≤ m)]
  have card : ((range (w443008 φ Q)).image fun k => (v089970 φ)^[k] Q).card = w443008 φ Q := by
    rw [card_image_of_injOn (by simpa [w443008] using Function.iterate_injOn_Iio_minimalPeriod), card_range]
  have fix : ∀ P ∈ (range (w443008 φ Q)).image fun k => (v089970 φ)^[k] Q, (v089970 φ)^[w443008 φ Q] P = P := fun P hP => by
    obtain ⟨k, -, rfl⟩ := mem_image.1 hP
    exact (Function.isPeriodicPt_minimalPeriod _ Q).apply_iterate k
  refine ⟨card ▸ key _ fix, fun P hP ne => ?_⟩
  have := key (insert P _) (forall_mem_insert _ _ _ |>.2 ⟨Function.iterate_fixed hP _, fix⟩)
  rw [card_insert_of_notMem, card] at this
  · omega
  intro h
  obtain ⟨k, hk, e⟩ := mem_image.1 h
  refine ne ((Function.iterate_fixed hP (w443008 φ Q - k)).symm.trans ?_)
  rw [← e, ← Function.iterate_add_apply, Nat.sub_add_cancel (mem_range.1 hk).le]
  exact Function.iterate_minimalPeriod

end w439130.w902588.w526801
