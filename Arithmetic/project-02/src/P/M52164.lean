import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w118680

open Height AdmissibleAbsValues Real Finset

lemma w076025 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} (s : Finset ι)
    (y : ι → K) (a : K) (C : ℝ) (hC : 0 ≤ C)
    (w075085 : ∀ v : AbsoluteValue K ℝ, max (v a) 1 ≤ C * ∏ i ∈ s, max (v (y i)) 1)
    (hna : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v →
      max (v a) 1 ≤ ∏ i ∈ s, max (v (y i)) 1) :
    mulHeight₁ a ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) := by
  simp only [mulHeight₁_eq, totalWeight]
  rw [prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  refine mul_le_mul (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity)
      fun v _ ↦ w075085 v) ?_ (finprod_nonneg fun _ ↦ by positivity)
      (Multiset.prod_map_nonneg fun _ _ ↦
        mul_nonneg hC (prod_nonneg fun _ _ ↦ by positivity))
  exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by positivity) (by fun_prop)
    fun v ↦ hna v.val (isNonarchimedean _ v.prop)

lemma w782596 {K : Type*} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (x : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (x i) ≤ B) :
    v (∑ i ∈ s, x i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine (w573381 _ _).trans (max_le (h b (mem_insert_self b s)) ?_)
    exact ih fun i hi ↦ h i (mem_insert_of_mem hi)

section
variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (d : ℕ) (c : ℕ → K) (a : K)

lemma v703945 : 1 ≤ ∏ i ∈ range (d + 1), max (v (c i)) 1 :=
  one_le_prod₀ fun _ _ ↦ le_max_right _ _

lemma w328339 (hd : c d ≠ 0) (h : ∑ i ∈ range (d + 1), c i * a ^ i = 0) :
    max (v a) 1 ≤ 2 * ((∏ i ∈ range (d + 1), max (v (c i)) 1) * max (v (c d)⁻¹) 1) := by
  set M := ∏ i ∈ range (d + 1), max (v (c i)) 1 with hM
  have hM1 : 1 ≤ M := v703945 v d c
  have hm1 : (1 : ℝ) ≤ max (v (c d)⁻¹) 1 := le_max_right _ _
  rcases le_or_gt (v a) 1 with ha | ha
  · rw [max_eq_right ha]; nlinarith
  rw [max_eq_left ha.le]
  set b := v a
  have hlead : c d * a ^ d = -∑ i ∈ range d, c i * a ^ i := by
    rw [sum_range_succ] at h; linear_combination h
  have w055743 : 0 < b ^ d := pow_pos (by linarith) d
  have h1 : v (c d) * b ^ d ≤ M * ∑ i ∈ range d, b ^ i := by
    have := congrArg v hlead
    rw [map_mul, map_pow, v.map_neg] at this
    rw [this, mul_sum]
    refine (v.sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
    rw [map_mul, map_pow]
    gcongr
    exact le_prod_max_one (mem_range.2 (by simp at hi; omega)) fun i ↦ v (c i)
  have w969259 : (∑ i ∈ range d, b ^ i) * (b - 1) = b ^ d - 1 := geom_sum_mul b d
  have h2 : v (c d) * (b - 1) * b ^ d ≤ M * b ^ d := by
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ b - 1)
    nlinarith
  have h3 : v (c d) * (b - 1) ≤ M := le_of_mul_le_mul_right h2 w055743
  have hinv : v (c d) * v (c d)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  have h4 : b - 1 ≤ M * v (c d)⁻¹ := by
    have := mul_le_mul_of_nonneg_right h3 (v.nonneg (c d)⁻¹)
    nlinarith
  have h5 : M * v (c d)⁻¹ ≤ M * max (v (c d)⁻¹) 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  nlinarith

lemma w417791 (w573381 : IsNonarchimedean v) (hd : c d ≠ 0)
    (h : ∑ i ∈ range (d + 1), c i * a ^ i = 0) :
    max (v a) 1 ≤ (∏ i ∈ range (d + 1), max (v (c i)) 1) * max (v (c d)⁻¹) 1 := by
  set M := ∏ i ∈ range (d + 1), max (v (c i)) 1 with hM
  have hM1 : 1 ≤ M := v703945 v d c
  have hm1 : (1 : ℝ) ≤ max (v (c d)⁻¹) 1 := le_max_right _ _
  rcases le_or_gt (v a) 1 with ha | ha
  · rw [max_eq_right ha]; nlinarith
  rw [max_eq_left ha.le]
  set b := v a
  have hlead : c d * a ^ d = -∑ i ∈ range d, c i * a ^ i := by
    rw [sum_range_succ] at h; linear_combination h
  rcases Nat.eq_zero_or_pos d with rfl | w372449
  · simp at hlead; exact absurd hlead hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hbe : 0 < b ^ e := pow_pos (by linarith) e
  have h1 : v (c (e + 1)) * b ^ (e + 1) ≤ M * b ^ e := by
    have := congrArg v hlead
    rw [map_mul, map_pow, v.map_neg] at this
    rw [this]
    refine w782596 w573381 _ _ _ (by positivity) fun i hi ↦ ?_
    rw [map_mul, map_pow]
    have hi' : i ≤ e := by simp at hi; omega
    have hc : v (c i) ≤ M :=
      le_prod_max_one (mem_range.2 (by omega)) fun i ↦ v (c i)
    have hp : b ^ i ≤ b ^ e := pow_le_pow_right₀ ha.le hi'
    exact mul_le_mul hc hp (by positivity) (by linarith)
  have h3 : v (c (e + 1)) * b ≤ M := by
    rw [pow_succ] at h1
    have : v (c (e + 1)) * b * b ^ e ≤ M * b ^ e := by linarith
    exact le_of_mul_le_mul_right this hbe
  have hinv : v (c (e + 1)) * v (c (e + 1))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  have h4 : b ≤ M * v (c (e + 1))⁻¹ := by
    have := mul_le_mul_of_nonneg_right h3 (v.nonneg (c (e + 1))⁻¹)
    nlinarith
  have h5 : M * v (c (e + 1))⁻¹ ≤ M * max (v (c (e + 1))⁻¹) 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  linarith

end

end w118680

theorem w118680 : w521633 := by
  intro _ E _ _ p α hp w432456
  classical
  set d := p.natDegree
  set c : ℕ → E := fun i ↦ p.coeff i with hc
  have hd : c d ≠ 0 := by simpa [hc, d] using hp
  have h : ∑ i ∈ Finset.range (d + 1), c i * α ^ i = 0 := by
    have := w432456
    rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range] at this
    simpa [hc] using this
  set y : ℕ → E := fun i ↦ if i = d + 1 then (c d)⁻¹ else c i with hy
  have w728137 : ∀ v : AbsoluteValue E ℝ, ∏ i ∈ Finset.range (d + 2), max (v (y i)) 1 =
      (∏ i ∈ Finset.range (d + 1), max (v (c i)) 1) * max (v (c d)⁻¹) 1 := by
    intro v
    rw [Finset.prod_range_succ]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp [hy, show i ≠ d + 1 by simp at hi; omega]
    · simp [hy]
  have hmul := w118680.w076025 (Finset.range (d + 2)) y α 2 (by norm_num)
    (fun v ↦ by rw [w728137]; exact w118680.w328339 v d c α hd h)
    (fun v w573381 ↦ by rw [w728137]; exact w118680.w417791 v d c α w573381 hd h)
  have hpos : ∀ i ∈ Finset.range (d + 2), 0 < Height.mulHeight₁ (y i) :=
    fun i _ ↦ Height.mulHeight₁_pos _
  have w463900 : Height.logHeight₁ α ≤ Height.totalWeight E * Real.log 2 +
      ∑ i ∈ Finset.range (d + 2), Height.logHeight₁ (y i) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    calc Real.log (Height.mulHeight₁ α)
        ≤ Real.log (2 ^ Height.totalWeight E * ∏ i ∈ Finset.range (d + 2),
            Height.mulHeight₁ (y i)) := Real.log_le_log (Height.mulHeight₁_pos α) hmul
      _ = _ := by
        rw [Real.log_mul (by positivity) (Finset.prod_pos hpos).ne', Real.log_pow,
          Real.log_prod (fun i hi ↦ (hpos i hi).ne')]
        rfl
  have hsum : ∑ i ∈ Finset.range (d + 2), Height.logHeight₁ (y i) =
      ∑ i ∈ Finset.range (d + 1), Height.logHeight₁ (c i) + Height.logHeight₁ (c d) := by
    rw [Finset.sum_range_succ, ← Height.logHeight₁_inv (c d)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        simp [hy, show i ≠ d + 1 by simp at hi; omega]
    · simp [hy]
  have hsupp : ∑ i ∈ Finset.range (d + 1), Height.logHeight₁ (c i) =
      ∑ i ∈ p.support, Height.logHeight₁ (p.coeff i) := by
    symm
    refine Finset.sum_subset Polynomial.supp_subset_range_natDegree_succ fun i _ hi ↦ ?_
    simp [Polynomial.notMem_support_iff.1 hi]
  have hlead :
      Height.logHeight₁ (c d) ≤ ∑ i ∈ Finset.range (d + 1), Height.logHeight₁ (c i) :=
    Finset.single_le_sum (fun i _ ↦ Height.zero_le_logHeight₁ (c i))
      (Finset.mem_range.2 (by omega))
  have w110546 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at h hd; simp at h; exact absurd h hd
    · exact h0
  have hw : (Height.totalWeight E : ℝ) = Module.finrank ℚ E := by
    exact_mod_cast NumberField.totalWeight_eq_finrank E
  have w203211 : Real.log 2 ≤ (d : ℝ) := by
    have := Real.log_two_lt_d9
    have : (1 : ℝ) ≤ d := by exact_mod_cast w110546
    linarith
  have hw0 : (0 : ℝ) ≤ Module.finrank ℚ E := by positivity
  have : (Module.finrank ℚ E : ℝ) * Real.log 2 ≤ (Module.finrank ℚ E : ℝ) * d :=
    mul_le_mul_of_nonneg_left w203211 hw0
  rw [hsum, hw, hsupp] at w463900
  rw [hsupp] at hlead
  linarith

end w439130.w285463.v861911
