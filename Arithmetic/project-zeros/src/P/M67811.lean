module
public import P.M34784
public import P.M00699
public import P.M88318
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

namespace w006559

theorem w437409 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc w125905 : ℝ} (hz : w125905 ≤ zc) (hS : w332475 w sc h η m k₀ k₁ lo U w125905) :
    w332475 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨h1, fun q _ a b => h2 q (hz.trans a) b⟩

theorem w422220 {ce c C₀ : ℕ} {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ} {M : ℕ}
    (s : w456370 ce c C₀ B x w743383 Θ sc h η M) (hc : 3 ≤ c) (hTY : sc.T ≤ sc.Y) :
    Θ ^ 3 ≤ sc.T ∧ 1 ≤ h ∧ 2 ≤ Real.log sc.T ∧ Real.log sc.T ≤ Real.log sc.Y ∧
      (c : ℝ) * Real.log sc.T ≤ sc.n ∧ Real.exp η ≤ 101 / 100 := by
  have w285456 := s.step.ge
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w134156 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
  have w240912 : (1000000 : ℝ) ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) w285456 3
    norm_num at h1
    linarith
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hh : 1 ≤ h := (one_le_pow₀ w857782).trans s.w370779.w712866
  have w800207 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have w948685 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log w404670 hTY
  have w043783 : (c : ℝ) * Real.log sc.T ≤ sc.n := by
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 (by nlinarith)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith [s.w731378, mul_le_mul_of_nonneg_left h1 hc0]
  have w354342 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have hη := s.step.w536597
    have w799375 := s.w890138
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hη h3.le]
  exact ⟨w134156, hh, w800207, w948685, w043783, w354342⟩

end w006559

open w006559

theorem w520694 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ}
    {w : w883580.w178017} {sc : w816080} {h η : ℝ} {M m : ℕ} {k₀ : ℤ} {U : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η M → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ w743383 → m ≤ sc.n →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    w332475 w sc h η m k₀ (w517947 η) (3 * sc.n * Real.log sc.Y) U
        (m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n) ∧
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨w308147, hF⟩ := w707852 1
  obtain ⟨w833587, hL⟩ := w502244.w746093 hH
  refine ⟨max w308147 w833587, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, w234599⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, w611620, w338353, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x w743383 Θ w sc h η M m k₀ U hx s hk₀ hX hm hU
  obtain ⟨w889606, -, w347194, w597920, w726002, -⟩ := hcF hx (w456370.mono hx w611620 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := w347194.trans (w597920.trans w726002)
  obtain ⟨w134156, hh, w800207, w948685, w251034, w354342⟩ := w422220 s hc3 hTY
  have w285456 := s.step.ge
  have w101576 := s.w183412
  have w799375 := s.w890138
  have w458178 : η ≠ 0 := w799375.ne'
  have w289208 := s.step.eta
  have w799847 := s.step.w536597
  have w327485 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have w917193 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have w671688 : Θ ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  have w879478 : 100 ≤ sc.T := by linarith
  have w419106 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.w917391
  have w143865 : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have w228017 : (cS : ℝ) ≤ c := by exact_mod_cast w338353
  have w768964 : 2 ≤ Real.log sc.Y := w800207.trans w948685
  have w231139 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right w228017 (by linarith)) w251034
  have hk₀' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk₀
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := Real.one_le_exp (by nlinarith)
  have w029736 : Real.exp (-(k₀ * η)) ≤ sc.T := hX.trans (w101576.trans w671688)
  have w415179 : 8 * Real.exp (-(k₀ * η)) ≤ sc.T := by linarith
  obtain ⟨q₀, hq, w854262, w419551⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊ (by
    have : 0 < ⌈3 * Real.exp (-(k₀ * η))⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hq3 : 3 * Real.exp (-(k₀ * η)) < q₀ :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast w854262)
  have w720522 : (q₀ : ℝ) ≤ 8 * Real.exp (-(k₀ * η)) := by
    have h1 : ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) < 3 * Real.exp (-(k₀ * η)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (q₀ : ℝ) ≤ 2 * ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) := by exact_mod_cast w419551
    linarith
  have w190203 : (0 : ℝ) < q₀ := by linarith
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w588376 := Real.log_two_lt_d9
  have w578897 : ((w517947 η : ℤ) : ℝ) < Real.log 2 / η + 1 := by rw [w517947]; exact Int.ceil_lt_add_one _
  have w215903 : Real.log 2 / η ≤ ((w517947 η : ℤ) : ℝ) := by rw [w517947]; exact Int.le_ceil _
  have w371724 : ((w517947 η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right w578897 w799375
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have w306636 : (0 : ℝ) < ((w517947 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos w203211 w799375) w215903
  have w166420 : k₀ ≤ w517947 η := by
    have : (0 : ℤ) < w517947 η := by exact_mod_cast w306636
    omega
  have w703382 : Real.exp (((w517947 η : ℤ) : ℝ) * η) ≤ 2 * (101 / 100) := by
    calc Real.exp (((w517947 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr w371724
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 * (101 / 100) := by linarith
  have w133930 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
  have w502249 : Real.exp ((w517947 η - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) := by
    have e : (((w517947 η : ℤ) : ℝ) - k₀) * η = ((w517947 η : ℤ) : ℝ) * η + (-(k₀ * η)) := by ring
    rw [e, Real.exp_add]
    have w966046 : 0 ≤ Real.exp (-(k₀ * η)) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right w703382 w966046
    have h2 := mul_le_mul_of_nonneg_right hq3.le (by linarith : (0 : ℝ) ≤ 1 - 1 / sc.T)
    have h3 := mul_le_mul_of_nonneg_left w133930 w966046
    linarith
  have hτ : (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ := by
    have w767044 : 0 < h := by linarith
    rw [mul_inv, ← Real.exp_neg]
    calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left w029736 (inv_nonneg.mpr w767044.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := s.w370779.w849148
  have hlen : ((w517947 η - k₀ : ℤ) : ℝ) ≤ sc.T := by
    push_cast
    have hneg : -(k₀ * η) ≤ Θ := by
      have := Real.add_one_le_exp (-(k₀ * η))
      linarith
    have hk : -(k₀ : ℝ) ≤ Θ ^ 2 := by
      have e : -(k₀ : ℝ) = (-(k₀ * η)) * η⁻¹ := by field_simp
      rw [e]
      calc (-(k₀ * η)) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hneg (inv_nonneg.mpr w799375.le)
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left w289208 (by linarith)
        _ = Θ ^ 2 := by ring
    have w029414 : ((w517947 η : ℤ) : ℝ) ≤ Θ + 1 := by
      have : Real.log 2 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr w799375.le) (by linarith)
      linarith
    linarith
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right w419106 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    have h2 := mul_le_mul_of_nonneg_left w768964 w143865
    linarith
  have w531711 : U ≤ sc.T / 4 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : sc.T ^ (1 / 2 : ℝ) = Real.sqrt sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have w306891 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h3 : 4 ≤ Real.sqrt sc.T := w306891 ▸ Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg sc.T)
    linarith
  have w142431 : Real.log q₀ ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_le_log w190203 w720522
  have w100591 : (m : ℝ) * Real.log q₀ + cS * Real.log sc.T ≤
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n :=
    add_le_add (mul_le_mul_of_nonneg_left w142431 (Nat.cast_nonneg m)) w231139
  have w754594 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have w730591 : Real.log (8 * Real.exp (-(k₀ * η))) ≤ Real.log sc.Y :=
    (Real.log_le_log (by linarith) w415179).trans w948685
  have w522194 : (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hm' w754594
    have h2 := mul_le_mul_of_nonneg_left w730591 w143865
    have h3 := mul_le_mul_of_nonneg_left w768964 w143865
    linarith
  exact ⟨w437409 w100591 (w234599 c w338353 B x w sc h η m k₀ (w517947 η) q₀ (3 * sc.n * Real.log sc.Y) U
    s.w370779 w889606 w799375 (by linarith) w166420 hq (w720522.trans w415179) w502249 w029736 hτ (w703382.trans (by linarith)) hlen
    hm hlo w531711), w522194⟩

theorem w954998 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ}
    {w : w883580.w178017} {sc : w816080} {h η : ℝ} {M m : ℕ} {U : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η M → m ≤ sc.n → U ≤ sc.T / 4 →
    w332475 w sc h η m 0 (w771498.w355499 η) (3 * sc.n * Real.log sc.Y) U (5 * sc.n * Real.log 2) ∧
      5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨w308147, hF⟩ := w707852 1
  obtain ⟨w833587, hL⟩ := w502244.w918270 hH
  refine ⟨max w308147 w833587, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, w234599⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, w611620, w338353, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x w743383 Θ w sc h η M m U hx s hm hU
  obtain ⟨w889606, -, w347194, w597920, w726002, -⟩ := hcF hx (w456370.mono hx w611620 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := w347194.trans (w597920.trans w726002)
  obtain ⟨w134156, hh, w800207, w948685, w251034, w354342⟩ := w422220 s hc3 hTY
  have w285456 := s.step.ge
  have w799375 := s.w890138
  have w458178 : η ≠ 0 := w799375.ne'
  have w289208 := s.step.eta
  have w799847 := s.step.w536597
  have w327485 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have w917193 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have w419106 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.w917391
  have w143865 : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have w228017 : (cS : ℝ) ≤ c := by exact_mod_cast w338353
  have w768964 : 2 ≤ Real.log sc.Y := w800207.trans w948685
  have w231139 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right w228017 (by linarith)) w251034
  have w445158 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have w033601 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have w578897 : ((w771498.w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [w771498.w355499]; exact Int.ceil_lt_add_one _
  have w215903 : Real.log 1.8 / η ≤ ((w771498.w355499 η : ℤ) : ℝ) := by rw [w771498.w355499]; exact Int.le_ceil _
  have w371724 : ((w771498.w355499 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right w578897 w799375
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have w306636 : (0 : ℝ) < ((w771498.w355499 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos w445158 w799375) w215903
  have w166420 : (0 : ℤ) ≤ w771498.w355499 η := by
    have : (0 : ℤ) < w771498.w355499 η := by exact_mod_cast w306636
    omega
  have w703382 : Real.exp (((w771498.w355499 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((w771498.w355499 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr w371724
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have w029414 : ((w771498.w355499 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr w799375.le) (by linarith)
    linarith
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have w356582 : Real.log 5 ≤ 3 * Real.log 2 := by
    have w734877 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← w734877]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have w116735 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have w100591 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 5 * sc.n * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm' w116735
    have h2 := mul_le_mul_of_nonneg_left w356582 w143865
    have h3 := mul_le_mul_of_nonneg_left w667311.le w143865
    linarith
  have w522194 : 5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_left w437485.le w143865
    have h2 := mul_le_mul_of_nonneg_left w768964 w143865
    linarith
  exact ⟨w437409 w100591 (w234599 c w338353 B x w sc h η m 0 (w771498.w355499 η)
    (3 * sc.n * Real.log sc.Y) U s.w370779 w889606 w799375 (by linarith) w166420
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact s.w370779.w669941)
    (w703382.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm (by
      have h1 := mul_le_mul_of_nonneg_right w419106 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
      have h2 := mul_le_mul_of_nonneg_left w768964 w143865
      linarith) hU), w522194⟩

end w920300.v468098.w167928
