module
public import P.M67458
public import P.M55831

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w058149 (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * w321066 x) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, norm_zero]
    exact (Real.exp_pos _).le
  set z : Fin (1 + 1) → K := Fin.cons 1 ![x]
  set w₀ : InfinitePlace K := InfinitePlace.mk σ
  have ha : w₀ x = ‖σ x‖ := InfinitePlace.apply σ x
  have w926984 : ∀ w : InfinitePlace K, w467041 w z = max 1 (w x) := fun w => by
    have h := w080180 (fun y => w y) x
    rw [show w 1 = 1 by simp] at h
    exact h
  have w674138 : ∀ v : FinitePlace K, w369295 v z = max 1 (v x) := fun v => by
    have h := w080180 (fun y => v y) x
    rw [show v 1 = 1 by simp] at h
    exact h
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace K, w369295 v z := by
    simp_rw [w674138]
    have hg : (Function.mulSupport fun v : FinitePlace K => max 1 (v x)).Finite := by
      refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v w573381 => ?_
      simp only [Function.mem_mulSupport] at w573381 ⊢
      intro h
      exact w573381 (by rw [h, max_self])
    calc (1 : ℝ) = ∏ᶠ _ : FinitePlace K, (1 : ℝ) := finprod_one.symm
      _ ≤ ∏ᶠ v : FinitePlace K, max 1 (v x) :=
        finprod_le_finprod₀ (by fun_prop) (fun _ => zero_le_one) hg (fun v => le_max_left _ _)
  have hinf : ‖σ x‖ ≤ ∏ w : InfinitePlace K, w467041 w z ^ w.mult := by
    simp_rw [w926984]
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace K => max 1 (w x) ^ w.mult)
      (Finset.mem_univ w₀)]
    have h1 : ‖σ x‖ ≤ max 1 (w₀ x) ^ w₀.mult := by
      rw [← ha]
      exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) InfinitePlace.mult_ne_zero)
    have h2 : 1 ≤ ∏ w ∈ Finset.univ.erase w₀, max 1 (w x) ^ w.mult :=
      calc (1 : ℝ) = ∏ w ∈ Finset.univ.erase w₀, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun w _ => one_le_pow₀ (le_max_left _ _))
    exact h1.trans (le_mul_of_one_le_right (by positivity) h2)
  have hR : ‖σ x‖ ≤ w126728 z := by
    rw [w126728]
    exact hinf.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hinf) hfin)
  have hpos : 0 < w126728 z := (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)).trans_le hR
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hh : (Module.finrank ℚ K : ℝ) * w321066 x = Real.log (w126728 z) := by
    rw [w321066, w819823, v818239]
    field_simp
    rfl
  rw [hh, Real.exp_log hpos]
  exact hR

private theorem w893363 (D : ℕ) : Real.exp D ≤ (3 : ℝ) ^ D := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le D

private theorem w033583 (σ : K →+* ℂ) (x : K) (h : ℕ) (hx : w321066 x ≤ h) :
    ‖σ x‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
  refine (w058149 σ x).trans ?_
  refine le_trans ?_ (w893363 _)
  rw [Real.exp_le_exp]
  push_cast
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

private theorem w970926 (σ : K →+* ℂ) (x : K) (h : ℕ) (hx0 : x ≠ 0)
    (hx : w321066 x ≤ h) : 1 / (3 : ℝ) ^ (Module.finrank ℚ K * h) ≤ ‖σ x‖ := by
  refine le_trans ?_ (w777965 K σ x hx0)
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (Real.exp_pos _) (le_trans ?_ (w893363 _))
  rw [Real.exp_le_exp]
  push_cast
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)

theorem w343946 : w673999 := by
  classical
  intro K _ _ σ p h hp hh y hy w432456
  set d := Module.finrank ℚ K
  set N := p.natDegree
  set l := p.natTrailingDegree
  set B : ℝ := (3 : ℝ) ^ (d * h) with w332491
  have hB : 0 < B := by positivity
  have w974735 : ∀ i, ‖σ (p.coeff i)‖ ≤ B := fun i => w033583 σ _ h (hh i)
  have w308160 : p.coeff l ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hp
  have w800715 : 1 / B ≤ ‖σ (p.coeff l)‖ := w970926 σ _ h w308160 (hh l)
  have h3 : (3 : ℝ) ^ (2 * d * h) = B * B := by
    rw [w332491, ← pow_add]
    congr 1
    ring
  rw [h3]
  have w286368 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hy1 : 1 ≤ ‖y‖
  · refine le_trans ?_ hy1
    rw [div_le_one (by positivity)]
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_le_mul hB1 hB1 zero_le_one hB.le]
  rw [not_le] at hy1
  have hsum : ∑ i ∈ Finset.range (N + 1), σ (p.coeff i) * y ^ i = 0 := by
    rw [← w432456, Polynomial.eval_eq_sum_range' (n := N + 1)]
    · simp only [Polynomial.coeff_map]
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  have hl : l ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le p.natTrailingDegree_le_natDegree)
  rw [← Finset.add_sum_erase _ _ hl] at hsum
  have hcard : ((Finset.range (N + 1)).erase l).card = N := by
    rw [Finset.card_erase_of_mem hl, Finset.card_range]
    simp
  have w220781 : ‖∑ i ∈ (Finset.range (N + 1)).erase l, σ (p.coeff i) * y ^ i‖ ≤
      N * (B * ‖y‖ ^ (l + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ (Finset.range (N + 1)).erase l, ‖σ (p.coeff i) * y ^ i‖
        ≤ ∑ _i ∈ (Finset.range (N + 1)).erase l, B * ‖y‖ ^ (l + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with w425870 | w425870
          · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree w425870, map_zero, zero_mul,
              norm_zero]
            positivity
          · rw [norm_mul, norm_pow]
            exact mul_le_mul (w974735 i) (pow_le_pow_of_le_one w286368.le hy1.le w425870) (by positivity)
              hB.le
      _ = N * (B * ‖y‖ ^ (l + 1)) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have w036682 : ‖σ (p.coeff l)‖ * ‖y‖ ^ l ≤ (N * B * ‖y‖) * ‖y‖ ^ l := by
    have hq : σ (p.coeff l) * y ^ l =
        -∑ i ∈ (Finset.range (N + 1)).erase l, σ (p.coeff i) * y ^ i :=
      eq_neg_of_add_eq_zero_left hsum
    calc ‖σ (p.coeff l)‖ * ‖y‖ ^ l = ‖σ (p.coeff l) * y ^ l‖ := by rw [norm_mul, norm_pow]
      _ ≤ N * (B * ‖y‖ ^ (l + 1)) := by rw [hq, norm_neg]; exact w220781
      _ = (N * B * ‖y‖) * ‖y‖ ^ l := by ring
  have w277633 : ‖σ (p.coeff l)‖ ≤ N * B * ‖y‖ := le_of_mul_le_mul_right w036682 (pow_pos w286368 l)
  have w313712 : 1 ≤ N * B * ‖y‖ * B := (div_le_iff₀ hB).mp (w800715.trans w277633)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hB.le hB.le) w286368.le]

end w439130.v447140.v804606
