import P.M96122
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem w654669 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < w467041 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => w (x j)) i)

private theorem w149660 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < w369295 v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => v (x j)) i)

private theorem w316353 {f : FinitePlace K → ℝ} (h : ∀ v, 0 < f v) :
    0 < ∏ᶠ v, f v := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_pos fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos

private theorem w937519 {y : Fin n → K} (hy : y ≠ 0) : 0 < w126728 y :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (w654669 w hy) _)
    (w316353 fun v => w149660 v hy)

private theorem w266678 (v : FinitePlace K) {ι : Type} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) : (∀ i ∈ s, v (f i) ≤ M) → v (∑ i ∈ s, f i) ≤ M := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NumberField K] in
private theorem w505877 (hn : 1 ≤ n) {x : Fin (n + 1) → K} (hx : w820413 x) :
    (fun j : Fin n => x j.succ) ≠ 0 := by
  intro h
  have w713276 : ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro hu
    have h0 : (0 : Fin (n + 1)) ∈ ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) := by
      rw [hu]
      exact Finset.mem_univ _
    exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp h0).symm
  have h1 := hx {(⟨0, hn⟩ : Fin n).succ} (Finset.singleton_nonempty _) w713276
  rw [Finset.sum_singleton] at h1
  exact h1 (congrFun h ⟨0, hn⟩)

theorem w021305 : w112082 := by
  intro K _ _ n hn x hs hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy0 : (fun j : Fin n => x j.succ) ≠ 0 := w505877 hn hx
  have w961844 : x ≠ 0 := fun h => hy0 (by funext j; simp [h])
  have hx0 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI1 : ∀ w : InfinitePlace K, w467041 w (fun j : Fin n => x j.succ) ≤ w467041 w x := by
    intro w
    simp only [w467041]
    exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => w (x i)) j.succ
  have hI2 : ∀ w : InfinitePlace K, w467041 w x ≤ n * w467041 w (fun j : Fin n => x j.succ) := by
    intro w
    simp only [w467041]
    have hb := Finite.bddAbove_range fun j : Fin n => w (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, w (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (w.1.nonneg _)
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [hx0, show w (-∑ j : Fin n, x j.succ) = w (∑ j : Fin n, x j.succ) from w.1.map_neg _]
      calc w (∑ j : Fin n, x j.succ) ≤ ∑ j : Fin n, w (x j.succ) := w.1.sum_le _ _
        _ ≤ ∑ _j : Fin n, ⨆ j : Fin n, w (x j.succ) :=
          Finset.sum_le_sum fun j _ => le_ciSup hb j
        _ = n * ⨆ j : Fin n, w (x j.succ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | succ j =>
      exact (le_ciSup hb j).trans (le_mul_of_one_le_left h0 (by exact_mod_cast hn))
  have hF : ∀ v : FinitePlace K, w369295 v x = w369295 v (fun j : Fin n => x j.succ) := by
    intro v
    simp only [w369295]
    have hb := Finite.bddAbove_range fun j : Fin n => v (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, v (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (v.1.nonneg _)
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      induction i using Fin.cases with
      | zero =>
        rw [hx0, show v (-∑ j : Fin n, x j.succ) = v (∑ j : Fin n, x j.succ) from v.1.map_neg _]
        exact w266678 v _ _ h0 fun j _ => le_ciSup hb j
      | succ j => exact le_ciSup hb j
    · exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => v (x i)) j.succ
  have hP1 : ∏ w : InfinitePlace K, w467041 w (fun j : Fin n => x j.succ) ^ w.mult ≤
      ∏ w : InfinitePlace K, w467041 w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w654669 w hy0).le _)
      (fun w _ => pow_le_pow_left₀ (w654669 w hy0).le (hI1 w) _)
  have hP2 : ∏ w : InfinitePlace K, w467041 w x ^ w.mult ≤
      (n : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, w467041 w (fun j : Fin n => x
          j.succ) ^ w.mult := by
    calc ∏ w : InfinitePlace K, w467041 w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((n : ℝ) * w467041 w (fun j : Fin n => x j.succ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w654669 w w961844).le _)
            (fun w _ => pow_le_pow_left₀ (w654669 w w961844).le (hI2 w) _)
      _ = _ := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have w298432 : 0 < ∏ᶠ v : FinitePlace K, w369295 v (fun j : Fin n => x j.succ) :=
    w316353 fun v => w149660 v hy0
  have hR : w126728 x = (∏ w : InfinitePlace K, w467041 w x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, w369295 v (fun j : Fin n => x j.succ) := by
    unfold w126728
    rw [finprod_congr hF]
  have w163894 : w126728 (fun j : Fin n => x j.succ) =
      (∏ w : InfinitePlace K, w467041 w (fun j : Fin n => x j.succ) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, w369295 v (fun j : Fin n => x j.succ) := rfl
  have w574433 := w937519 hy0
  have w389279 : w126728 (fun j : Fin n => x j.succ) ≤ w126728 x := by
    rw [hR, w163894]
    exact mul_le_mul_of_nonneg_right hP1 w298432.le
  have w872992 : w126728 x ≤ (n : ℝ) ^ Module.finrank ℚ K * w126728 (fun j : Fin n => x j.succ) := by
    rw [hR, w163894, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP2 w298432.le
  constructor
  · unfold v818239
    exact div_le_div_of_nonneg_right (Real.log_le_log w574433 w389279) hd.le
  · unfold v818239
    have w463900 : Real.log (w126728 x) ≤
        (Module.finrank ℚ K : ℝ) * Real.log n + Real.log (w126728 (fun j : Fin n => x j.succ)) := by
      calc Real.log (w126728 x)
          ≤ Real.log ((n : ℝ) ^ Module.finrank ℚ K * w126728 (fun j : Fin n => x j.succ)) :=
            Real.log_le_log (w574433.trans_le w389279) w872992
        _ = _ := by rw [Real.log_mul (pow_pos hn' _).ne' w574433.ne', Real.log_pow]
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith

end w403962.w560503
