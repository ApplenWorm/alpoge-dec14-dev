import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M15334

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module w439130.V w439130.V.w618655 v746865
open NumberField Height Module w439130.V w439130.V.w618655 v746865

namespace w421722

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

lemma w387748 [Nonempty ι] (v : AbsoluteValue K ℝ) (x : ι → K) :
    ⨆ p : ι × ι, v (x p.1 - x p.2) ≤ 2 * ⨆ i, v (x i) := by
  refine ciSup_le fun p => ?_
  have h1 : v (x p.1) ≤ ⨆ i, v (x i) := Finite.le_ciSup_of_le p.1 le_rfl
  have h2 : v (x p.2) ≤ ⨆ i, v (x i) := Finite.le_ciSup_of_le p.2 le_rfl
  have h3 : v (x p.1 - x p.2) ≤ v (x p.1) + v (x p.2) := by
    simpa [sub_eq_add_neg] using v.add_le (x p.1) (-x p.2)
  linarith

lemma w596914 [Nonempty ι] {v : AbsoluteValue K ℝ}
    (w573381 : IsNonarchimedean v) (x : ι → K) :
    ⨆ p : ι × ι, v (x p.1 - x p.2) ≤ ⨆ i, v (x i) := by
  refine ciSup_le fun p => ?_
  have h1 : v (x p.1) ≤ ⨆ i, v (x i) := Finite.le_ciSup_of_le p.1 le_rfl
  have h2 : v (x p.2) ≤ ⨆ i, v (x i) := Finite.le_ciSup_of_le p.2 le_rfl
  have h3 : v (x p.1 - x p.2) ≤ max (v (x p.1)) (v (x p.2)) := by
    simpa [sub_eq_add_neg] using w573381 (x p.1) (-x p.2)
  exact h3.trans (max_le h1 h2)

variable [AdmissibleAbsValues K]

lemma w803937 (x : ι → K) :
    mulHeight (fun p : ι × ι => x p.1 - x p.2) ≤ 2 ^ totalWeight K * mulHeight x := by
  have H₀ : 1 ≤ 2 ^ totalWeight K * mulHeight x :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_mulHeight x)
  rcases eq_or_ne (fun p : ι × ι => x p.1 - x p.2) 0 with h | h
  · simpa only [h, mulHeight_zero] using H₀
  rcases eq_or_ne x 0 with rfl | hx
  · exact absurd (funext fun p => by simp) h
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  rw [mulHeight_eq h, mulHeight_eq hx, ← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (by positivity)
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _))
  · rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => w387748 v x
  · refine finprod_le_finprod₀ (by fun_prop)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop) fun v => ?_
    exact w596914 (isNonarchimedean _ v.prop) x

lemma w012827 (x : ι → K) :
    logHeight (fun p : ι × ι => x p.1 - x p.2) ≤ totalWeight K * Real.log 2 + logHeight x := by
  simp only [logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight fun p : ι × ι => x p.1 - x p.2)
      ≤ Real.log (2 ^ totalWeight K * mulHeight x) :=
        Real.log_le_log (mulHeight_pos _) (w803937 x)
    _ = totalWeight K * Real.log 2 + Real.log (mulHeight x) := by
        rw [Real.log_mul (by positivity) (mulHeight_ne_zero x), Real.log_pow]

end w421722

theorem w421722 : w377882 := by
  intro F _ _ d y hy
  rcases lt_or_ge d 2 with hd | hd
  · left
    have h0 : (fun p : Fin d × Fin d => y p.1 - y p.2) = 0 := by
      funext p
      have : p.1 = p.2 := Fin.ext (by omega)
      simp [this]
    simp only [w266979, h0, logHeight_zero]
  · right
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have w754179 : (1 : Fin (d' + 2)) ≠ 0 := by simp
    have hc : y 1 - y 0 ≠ 0 := sub_ne_zero.mpr fun h => w754179 (hy h)
    set c := y 1 - y 0 with w215133
    have hdiff : ∀ i j, (y i - y 0) / c - (y j - y 0) / c = c⁻¹ * (y i - y j) := by
      intro i j; field_simp; ring
    refine ⟨d', fun i => (y i - y 0) / c, rfl, ?_, by simp, div_self hc, ?_, ?_⟩
    · intro i j h
      apply hy
      simp only at h
      have h' := hdiff i j
      rw [h, sub_self] at h'
      have := (mul_eq_zero.mp h'.symm).resolve_left (inv_ne_zero hc)
      exact sub_eq_zero.mp this
    · ext w
      have hw : 0 < w c⁻¹ := NumberField.FinitePlace.pos_iff.mpr (inv_ne_zero hc)
      simp only [w079489, Set.mem_ofPred_eq, hdiff, map_mul, mul_lt_mul_iff_right₀ hw]
    · have hs : (fun p : Fin (d' + 2) × Fin (d' + 2) => y p.1 - y p.2) =
          c • fun p : Fin (d' + 2) × Fin (d' + 2) => (y p.1 - y 0) / c - (y p.2 - y 0) / c := by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, hdiff, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      have h1 := w421722.w012827 (fun i => (y i - y 0) / c)
      have h2 : (totalWeight F : ℝ) * Real.log 2 ≤ finrank ℚ F := by
        rw [totalWeight_eq_finrank F]
        have := Real.log_two_lt_d9
        have : (0 : ℝ) ≤ finrank ℚ F := by positivity
        nlinarith
      simp only [w266979]
      rw [hs, logHeight_smul_eq_logHeight _ hc]
      linarith

end w439130.w705092.w374723
