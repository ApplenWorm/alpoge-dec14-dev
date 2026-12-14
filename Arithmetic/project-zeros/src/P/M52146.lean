module
public import P.M48366
public import P.M00513

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w794101

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w964203 (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : w816080) (M r N : ℕ),
    w648824.w841544 sc → 100 ≤ Θ → Θ ^ c ≤ sc.T → (M : ℝ) ≤ Θ → r + 1 ≤ M → N ≤ M →
    4 * (((r : ℝ) + 1) * r * (w648824.v670591 sc 1 * Real.sqrt N) +
        8 * ((r : ℝ) + 1) * r * w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + w648824.v670591 sc 5) ≤
      Θ ^ (-A) * Real.sqrt M / 10 := by
  classical
  refine ⟨243 * (⌈A⌉₊ + 6), ?_⟩
  intro c hc Θ sc M r N w889606 hΘ w731313 w812362 hrM hNM
  set a := ⌈A⌉₊ with w112074
  set K := a + 6 with w347109
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w889606.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w423507 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos w650868
  have hc1 : 1 ≤ c := le_trans (by omega) hc
  set u := (Θ ^ K)⁻¹ with w428303
  have hu0 : 0 ≤ u := by positivity
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) w731313
  have w462571 : ∀ k, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ w650868 hk) w731313
  have w774032 : Θ ^ K ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h := w462571 (K * 243) (by omega)
    rw [pow_mul] at h
    calc Θ ^ K = ((Θ ^ K) ^ 243) ^ (((243 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
  have w337467 : w648824.v670591 sc 5 ≤ u := by
    have e : w648824.v670591 sc 5 = (sc.T ^ (((243 : ℕ) : ℝ)⁻¹))⁻¹ := by
      unfold w648824.v670591
      rw [Real.rpow_neg w404670.le]
      norm_num
    rw [e]
    exact inv_anti₀ (by positivity) w774032
  have he1 : w648824.v670591 sc 1 ≤ u := by
    refine le_trans ?_ w337467
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w689903 : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; positivity
  have w500841 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  have w000959 : sc.T⁻¹ ≤ u ^ 2 := by
    have h := w462571 (K * 2) (by omega)
    rw [w428303, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) h
  have w463283 : (M : ℝ) ≤ sc.T := w812362.trans w671688
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w941848 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    unfold w001460
    have h1 : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T⁻¹ := by
      rw [← Real.rpow_mul w404670.le, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h3 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
      rw [Real.rpow_neg w404670.le]
      norm_cast
    have h2 : sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
      rw [h3]
      have hp : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
      calc (sc.T ^ 3)⁻¹ * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ (sc.T ^ 3)⁻¹ * (sc.T * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul w463283 w941848 hp w404670.le) (by positivity)
        _ = sc.T⁻¹ := by field_simp
    have h4 : 3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤
        4 * sc.T⁻¹ := by linarith
    have h5 : Real.sqrt (4 * sc.T⁻¹) ≤ 2 * u := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have w911673 : Real.sqrt sc.T⁻¹ ≤ u := (Real.sqrt_le_sqrt w000959).trans_eq (Real.sqrt_sq hu0)
      linarith
    exact (Real.sqrt_le_sqrt h4).trans h5
  have w532320 : 0 ≤ w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hr : (r : ℝ) + 1 ≤ M := by exact_mod_cast hrM
  have hP : ((r : ℝ) + 1) * r ≤ Θ ^ 2 := by
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  have hP0 : (0 : ℝ) ≤ ((r : ℝ) + 1) * r := by positivity
  have hsN : Real.sqrt N ≤ Θ := by
    have hN : (N : ℝ) ≤ Θ ^ 2 := by
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      nlinarith
    exact (Real.sqrt_le_sqrt hN).trans_eq (Real.sqrt_sq w423507.le)
  have t1 : ((r : ℝ) + 1) * r * (w648824.v670591 sc 1 * Real.sqrt N) ≤ Θ ^ 2 * (u * Θ) :=
    mul_le_mul hP (mul_le_mul he1 hsN (Real.sqrt_nonneg _) hu0) (by positivity) (by positivity)
  have t2 : 8 * ((r : ℝ) + 1) * r * w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 8 * Θ ^ 2 * (2 * u) := by
    have e : 8 * ((r : ℝ) + 1) * r * w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) =
        8 * (((r : ℝ) + 1) * r) * w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hk w532320 (by positivity)
  have w134156 : (720 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have w573381 : (Θ ^ 3)⁻¹ ≤ 1 / 720 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact w134156
  have huv : u = (Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹) := by
    rw [w428303, w347109, show a + 6 = a + 3 + 3 by omega, pow_add, pow_add, mul_inv, mul_inv, mul_assoc]
  have hwa : 0 ≤ (Θ ^ a)⁻¹ := by positivity
  have w961853 : 0 ≤ (Θ ^ 3)⁻¹ := by positivity
  have w552982 : Θ ^ 3 * (Θ ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hL : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ (Θ ^ a)⁻¹ / 10 := by
    have h2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
    have h1 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ w650868
    have hb : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ 72 * Θ ^ 3 * u := by
      have e : Θ ^ 2 * (u * Θ) = Θ ^ 3 * u := by ring
      rw [e]
      nlinarith
    refine hb.trans ?_
    rw [huv]
    have e2 : 72 * Θ ^ 3 * ((Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹)) =
        72 * (Θ ^ a)⁻¹ * (Θ ^ 3 * (Θ ^ 3)⁻¹) * (Θ ^ 3)⁻¹ := by ring
    rw [e2, w552982]
    nlinarith
  have hR : (Θ ^ a)⁻¹ / 10 ≤ Θ ^ (-A) * Real.sqrt M / 10 := by
    have hA : A ≤ (a : ℝ) := Nat.le_ceil A
    have h1 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg w423507.le]
      exact Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
    have hM1 : (1 : ℝ) ≤ M := le_trans (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hr
    have h2 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
    have h3 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) * Real.sqrt M :=
      le_trans h1 (le_mul_of_one_le_right (by positivity) h2)
    linarith
  have hsum : 4 * (((r : ℝ) + 1) * r * (w648824.v670591 sc 1 * Real.sqrt N) +
      8 * ((r : ℝ) + 1) * r * w001460 (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + w648824.v670591 sc 5) ≤
      4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) := by linarith
  exact (hsum.trans hL).trans hR

end w920300.v599355.w794101
