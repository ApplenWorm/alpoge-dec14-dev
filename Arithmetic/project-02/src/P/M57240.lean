import P.M73727

noncomputable section

open NumberField Height Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w475116

theorem w232788 {E : Type} [Field E] {n : ℕ} {u : E} {α : Fin (n + 1) → E}
    (h : v220501 n u = ∏ i, (X - C (α i))) : ∑ i, α i = -u ^ n := by
  have h₁ := prod_X_sub_C_coeff_card_pred Finset.univ α (by simp)
  have h₂ := coeff_pow_of_natDegree_le (p := C ((n : E) ^ n) + C u * X) (m := n) (n := 1) (by compute_degree)
  rw [mul_one, coeff_add, coeff_C_succ, coeff_C_mul, coeff_X_one, zero_add, mul_one] at h₂
  rw [← h, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, v220501, coeff_add, h₂, coeff_X_pow] at h₁
  simpa [neg_eq_iff_eq_neg] using h₁.symm

theorem w156197 {E : Type} [Field E] {n : ℕ} (hn : 0 < n) {u : E} {α : Fin (n + 1) → E}
    (h : v220501 n u = ∏ i, (X - C (α i))) (v : AbsoluteValue E ℝ) (w573381 : v n = n) :
    ∃ j, v (α j) ≤ (n : ℝ) ^ n := by
  by_contra! hlt
  have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have h₁ := congrArg (fun f => v (eval 0 f)) h
  simp only [v220501, eval_add, eval_pow, eval_X, eval_C, eval_mul, mul_zero, add_zero, eval_prod, eval_sub, zero_sub,
    zero_pow n.succ_ne_zero, zero_add, map_pow, map_prod, w573381, AbsoluteValue.map_neg] at h₁
  have h₂ : ∏ _i : Fin (n + 1), (n : ℝ) ^ n < ∏ i, v (α i) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity) (fun i _ => hlt i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← h₁] at h₂
  exact absurd (pow_le_pow_right₀ ha n.le_succ) h₂.not_ge

theorem w500133 {E : Type} [Field E] {n : ℕ} (hn : 0 < n) {u : E} {α : Fin (n + 1) → E}
    (h : v220501 n u = ∏ i, (X - C (α i))) (v : AbsoluteValue E ℝ) (w573381 : v n = n) {t : ℝ}
    (ht : 2 * (n + 1) * (n : ℝ) ^ n ≤ t) (htu : t ≤ v u) :
    ∃ p : Fin (n + 1) × Fin (n + 1), t ^ n / (2 * (n + 1)) ≤ v (α p.1 - α p.2) := by
  obtain ⟨j, hj⟩ := w156197 hn h v w573381
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v (α i - α j)) Finset.univ_nonempty
  have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
  have w038255 : 1 ≤ t := by nlinarith
  have h₁ : t ^ n ≤ (n + 1) * (v (α i - α j) + (n : ℝ) ^ n) :=
    calc t ^ n ≤ v u ^ n := pow_le_pow_left₀ (by linarith) htu n
      _ = v (∑ k, α k) := by rw [w232788 h, v.map_neg, map_pow]
      _ ≤ ∑ k, v (α k) := v.sum_le _ _
      _ ≤ ∑ _k : Fin (n + 1), (v (α i - α j) + (n : ℝ) ^ n) := Finset.sum_le_sum fun k hk => by
          have := v.add_le (α k - α j) (α j)
          rw [sub_add_cancel] at this
          linarith [hi k hk]
      _ = _ := by simp [mul_add]
  have h₂ : t ≤ t ^ n := le_self_pow₀ w038255 hn.ne'
  refine ⟨(i, j), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem w014401 {E ι : Type} [Field E] [NumberField E] [Finite ι] (x : ι → E) {K : ℕ} (hK : 0 < K) {c : ℝ}
    (hc : 0 < c) (hinf : ∀ v : InfinitePlace E, ∃ p, c ≤ v (x p)) (hfin : ∀ w : FinitePlace E, ∃ p, w K ≤ w (x p)) :
    (c / K) ^ finrank ℚ E ≤ mulHeight x := by
  have w075212 : (K : E) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hy : (K : E)⁻¹ • x ≠ 0 := by
    obtain ⟨p, hp⟩ := hinf (Classical.arbitrary _)
    refine smul_ne_zero (inv_ne_zero w075212) fun h0 => ?_
    rw [h0, Pi.zero_apply, map_zero] at hp
    exact hc.not_ge hp
  rw [← mulHeight_smul_eq_mulHeight x (inv_ne_zero w075212), NumberField.mulHeight_eq hy]
  refine le_trans ?_ (le_mul_of_one_le_right ?_ (one_le_finprod fun w => ?_))
  · rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := hinf v
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, InfinitePlace.map_natCast, div_eq_inv_mul]
    gcongr
  · exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  · obtain ⟨p, hp⟩ := hfin w
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rwa [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, le_inv_mul_iff₀ (FinitePlace.pos_iff.mpr w075212), mul_one]

end w475116

theorem w284971 : w042115 := by
  intro hw n hn
  obtain ⟨K, hK, w834004⟩ := hw n hn
  have w143865 : 0 < n := by omega
  refine ⟨max 1 (max (2 * (n + 1) * (n : ℝ) ^ n) (Real.log (2 * (n + 1) * K))), le_max_left _ _, ?_⟩
  intro E _ _ u α t hu h ht htu
  obtain ⟨w038255, w342257, -⟩ : 1 ≤ t ∧ 2 * (n + 1) * (n : ℝ) ^ n ≤ t ∧ _ := by simpa only [max_le_iff] using ht
  have hbound := w475116.w014401 (fun p : Fin (n + 1) × Fin (n + 1) => α p.1 - α p.2) hK
    (c := t ^ n / (2 * (n + 1))) (by positivity)
    (fun v => w475116.w500133 w143865 h v.1 (v.map_natCast n) w342257 (htu v)) fun w => by
      have hwu : w u ≤ 1 := by
        rw [← w.norm_embedding_eq]
        exact FinitePlace.norm_le_one E w.maximalIdeal (⟨u, hu⟩ : 𝓞 E)
      obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : Fin (n + 1) × Fin (n + 1) => w.1 (α p.1 - α p.2))
      exact ⟨p, (w834004 E u α w hwu h).trans hp.ge⟩
  have w463900 := Real.log_le_log (by positivity) hbound
  rw [Real.log_pow, div_div, Real.log_div (by positivity) (by positivity), Real.log_pow] at w463900
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (Nat.cast_nonneg _)) w463900
  exact le_max_of_le_right (le_max_right _ _)

end w439130.w705092.w564828
