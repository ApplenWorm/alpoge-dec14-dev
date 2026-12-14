import P.M89418

namespace w439130.w824234

namespace w180488

open MvPolynomial NumberField Height Finset

theorem w076025 {K : Type} [Field K] [NumberField K] (H : MvPolynomial (Fin 1) ℤ) (α : K)
    (hH : H ≠ 0) (w432456 : aeval (fun _ => α) H = 0) :
    mulHeight₁ α ≤ (∑ m ∈ H.support, |(H.coeff m : ℝ)|) ^ Module.finrank ℚ K := by
  obtain ⟨m, hm, hmax⟩ := H.support.exists_max_image (fun m => m 0)
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hH))
  set S := ∑ m ∈ H.support, |(H.coeff m : ℝ)|
  have hc0 : (H.coeff m : K) ≠ 0 := Int.cast_ne_zero.2 (MvPolynomial.mem_support_iff.1 hm)
  have w887421 := prod_abs_eq_one hc0
  rw [NumberField.mulHeight₁_eq]
  have hA : (∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) *
      ∏ w : InfinitePlace K, w (H.coeff m : K) ^ w.mult ≤ S ^ Module.finrank ℚ K := by
    rw [← Finset.prod_mul_distrib, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [mul_comm, w.map_intCast, Int.norm_eq_abs]
    exact w159989 H α w432456 hm hmax w.1 fun z => by rw [← Int.norm_eq_abs]; exact w.map_intCast z
  have w179759 : Function.HasFiniteMulSupport fun v : FinitePlace K => max (v α) 1 := by
    rcases eq_or_ne α 0 with h | h
    · simp only [h, map_zero, zero_le_one, max_eq_right]
      exact Function.hasFiniteMulSupport_one
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h) fun v w573381 => ?_
      simp only [Function.mem_mulSupport] at w573381 ⊢
      intro h1
      apply w573381
      rw [h1, max_self]
  have w671499 := FinitePlace.hasFiniteMulSupport hc0
  have hB : (∏ᶠ v : FinitePlace K, max (v α) 1) * ∏ᶠ v : FinitePlace K, v (H.coeff m : K) ≤ 1 := by
    rw [← finprod_mul_distrib w179759 w671499]
    have hfin : Set.Finite _ := Set.Finite.union w179759 w671499
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) fun v w573381 => by
      rw [Set.Finite.coe_toFinset]; exact Function.mulSupport_mul _ _ w573381]
    refine Finset.prod_le_one₀ (fun v _ => by positivity) fun v _ => ?_
    rw [mul_comm]
    exact w674654 H α w432456 hm hmax v.1 (fun x y => v.add_le x y) fun z =>
      (show IsNonarchimedean (v.1 : K → ℝ) from fun x y => v.add_le x y).apply_intCast_le_one
        (map_zero_le v.1 1) (map_one v.1) (map_neg_eq_map v.1)
  calc (∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) * ∏ᶠ v : FinitePlace K, max (v α) 1
      = ((∏ w : InfinitePlace K, max (w α) 1 ^ w.mult) *
          ∏ w : InfinitePlace K, w (H.coeff m : K) ^ w.mult) *
        ((∏ᶠ v : FinitePlace K, max (v α) 1) * ∏ᶠ v : FinitePlace K, v (H.coeff m : K)) := by
        rw [mul_mul_mul_comm, w887421, mul_one]
    _ ≤ S ^ Module.finrank ℚ K * 1 := mul_le_mul hA hB
        (mul_nonneg (finprod_nonneg fun _ => by positivity) (finprod_nonneg fun _ => by positivity))
        (by positivity)
    _ = S ^ Module.finrank ℚ K := mul_one _

theorem w443546 {K : Type} [Field K] [NumberField K] (H : MvPolynomial (Fin 1) ℤ) (α : K)
    (hH : H ≠ 0) (w432456 : aeval (fun _ => α) H = 0) (s : ℕ) (hb : V.w618655.v992012 s H) :
    logHeight₁ α ≤ Module.finrank ℚ K * (s * Real.log 2) := by
  have h1 := w076025 H α hH w432456
  have hS : ∑ m ∈ H.support, |(H.coeff m : ℝ)| ≤ 2 ^ s := by
    have : ((∑ a ∈ H.support, (H.coeff a).natAbs : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast hb.2
    rw [Nat.cast_sum] at this
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  rw [logHeight₁_eq_log_mulHeight₁]
  calc Real.log (mulHeight₁ α) ≤ Real.log (((2 : ℝ) ^ s) ^ Module.finrank ℚ K) :=
        Real.log_le_log (mulHeight₁_pos α) (h1.trans (pow_le_pow_left₀ (by positivity) hS _))
    _ = Module.finrank ℚ K * (s * Real.log 2) := by rw [Real.log_pow, Real.log_pow]

theorem w527919 {K : Type} [Field K] [NumberField K] {N : ℕ} (y : Fin N → K) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → K) ≤ ∑ j, logHeight₁ (y j) := by
  let x : Fin N → Fin 2 → K := fun j => ![y j, 1]
  have hx : ∀ j, x j ≠ 0 := fun j h => by simpa [x] using congrFun h 1
  let g : Fin (N + 1) → Fin N → Fin 2 := fun k j => if k = j.succ then 0 else 1
  have hcomp : (Fin.cons 1 y : Fin (N + 1) → K) = (fun I : Fin N → Fin 2 => ∏ j, x j (I j)) ∘ g := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [g, x, (Fin.succ_ne_zero _).symm]
    · rw [Fin.cons_succ, Function.comp_apply, Finset.prod_eq_single i]
      · simp [g, x]
      · intro j _ hj
        simp [g, x, Fin.succ_inj, Ne.symm hj]
      · simp
  rw [hcomp]
  refine (logHeight_comp_le _ _).trans ?_
  rw [logHeight_fun_prod_eq hx]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => (logHeight₁_eq_logHeight (y j)).symm)

end w180488

open MvPolynomial NumberField Height in
theorem w734926 : w180488 := by
  intro s N x hD F _ _ i y hy
  dsimp only
  have hj : ∀ j : Fin N, logHeight₁ (y j) ≤ Module.finrank ℚ F * (s * Real.log 2) := by
    intro j
    obtain ⟨H, w152520, w954584, hH⟩ := hD [j.1] rfl (by simp)
    have key : ∀ H' : MvPolynomial (Fin 1) ℤ, aeval (fun _ => x j) H' = 0 →
        aeval (fun _ => y j) H' = 0 := by
      intro H' h'
      apply i.injective
      rw [map_zero, ← h', w180488.w877722, w180488.w877722, map_sum]
      simp [hy j]
    have hxj : (fun l : Fin [j.1].length => x ([j.1].get l)) = fun _ => x j := funext fun l => by simp
    rw [hxj] at hH
    exact w180488.w443546 H (y j) w152520 (key H hH) s w954584
  have hl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD0 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have e1 : (s : ℝ) * Real.log 2 ≤ s + 1 := by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ ∑ j, logHeight₁ (y j) := w180488.w527919 y
    _ ≤ ∑ _j : Fin N, (Module.finrank ℚ F * (s * Real.log 2)) := Finset.sum_le_sum fun j _ => hj j
    _ = (N * Module.finrank ℚ F : ℝ) * (s * Real.log 2) := by simp [mul_assoc]
    _ ≤ (N * Module.finrank ℚ F : ℝ) * (s + 1) := mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = ((Module.finrank ℚ F * (N * (s + 1)) : ℕ) : ℝ) * 1 := by push_cast; ring
    _ ≤ ((Module.finrank ℚ F * (N * (s + 1)) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end w439130.w824234
