import P.M89658

noncomputable section
namespace w439130.w906888.w682013.v992012

open NumberField Module

private theorem w309428 {J : ℝ} (w513829 : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul w513829]
  congr 1
  ring

private theorem w769687 (F : Type) [Field F] [NumberField F] (Ω : v862333 F) :
    Ω.r ≤ v436608 F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem w515940 : w878738 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, w605702, -, w907243, w866059, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.w641148.w233750
  have w147913 : 11 * (n : ℝ) + 20 ≤ t := h.w641148.w115822.2.1
  have w579674 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w906024 : (20 : ℝ) ≤ J := h.w641148.w144903
  have w632629 : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.w641148.w006057
  have w885669 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [w605702]
  have w239942 : t ^ b ≤ (S.lam : ℝ) := by rw [w885669, h.num.lam]; exact Nat.le_ceil _
  have w667311 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [w885669, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) w038255]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have w462571 (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, w309428 w632629.le]
  have w380577 : J = c ^ 20 := by
    rw [← w462571 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [w380577]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have w009678 : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) w579674 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ w038255 (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have w110310 : (S.w392597 : ℝ) ≤ c ^ 5 := by
    rw [w907243, h.num.w392597, ← w462571 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have w410301 : c ^ 4 ≤ (S.w392597 : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← w462571 5 (1 / 4) (by norm_num), ← h.num.w392597, ← w907243, w462571 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have w575453 : S.w894435 ≤ c ^ 12 := by
    have hsq : (S.w392597 : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) w110310 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [v501792.w894435, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left w009678 (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have w045662 : 0 ≤ S.w894435 := by rw [v501792.w894435, hc₀]; positivity
  have w714987 : S.w894435 ≤ J ^ 3 := by
    rw [w380577, ← pow_mul]
    exact w575453.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have w037866 : (S.w392597 : ℝ) ≤ J := by
    rw [w380577]; exact w110310.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.w118401.2.1
  have w725415 (r : ℕ) (hr : r ≤ 40 * n * v436608 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have w656565 : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.w118401.1; omega))
      (by have := h.par.w118401.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ w038255 hb).trans w239942, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    w147913⟩
  ·
    rw [w462571 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right w667311 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log w632629).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.w641148.w115411
    rw [Real.exp_neg]
    exact inv_anti₀ w632629 hle
  ·
    simpa using w725415 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ w656565
      _ ≤ U := w725415 G.r G.r_le
  ·
    exact (w769687 A.F Ω).trans h.par.degree.1
  ·
    rw [w462571 12 (3 / 5) (by norm_num)]
    exact w575453
  ·
    rw [v501792.w456622, w866059, hη, h.num.w806956, h.num.η]
    positivity
  ·
    rw [v501792.w456622, w866059, hη, h.num.w806956, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [v501792.v159054, hη, h.num.η]
    have w000344 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ w038255 (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left w579674 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.w392597 : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.w392597 : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ w632629 (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : w836812 A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have w431676 : 0 ≤ w213190 A.F n := by unfold w213190; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.w118401.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ w740804 A.F + w848556 A.F + w213190 A.F n
      · nlinarith
      · linarith
    have w011952 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left w906024 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [w462571 4 (1 / 5) (by norm_num)]
    exact w410301
  ·
    rw [w462571 5 (1 / 4) (by norm_num)]
    exact w110310

end w439130.w906888.w682013.v992012
