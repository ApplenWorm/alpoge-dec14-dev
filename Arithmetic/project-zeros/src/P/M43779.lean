module

public import P.M34784
public import P.M00699
public import P.M67811
public import P.M29408
public import P.M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w078865

theorem w797916 {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have w404670 : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul w404670, ← Real.rpow_neg w404670]; norm_num

theorem w478936 {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 100) : (w771498.w355499 η : ℝ) * η ≤ 1 := by
  unfold w771498.w355499
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem w129420 {η : ℝ} (hη : 0 < η) : 0 ≤ w771498.w355499 η := by
  unfold w771498.w355499
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem w029587 {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have w404670 : 0 < T := by linarith
  have w308160 : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one w308160
  have w462571 : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) w404670]
    norm_cast
  have w693883 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [w693883, ← w462571]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [w693883]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), w462571, Real.rpow_one]; ring

end w920300.v468098.w167928.w078865

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.v811615

set_option maxHeartbeats 800000 in
theorem w938135 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ}
    {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {D R o ε U : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ w743383 → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : v568754 w sc h η (w079898 h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → w648824.w974681 sc (w858600 h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            w648824.w974681 sc (w858600 h η (w079898 h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, w285604⟩ := w274528
  obtain ⟨w601006, w355463, hW⟩ := w954998 hH
  obtain ⟨w308147, hF⟩ := w707852 (max w355463 (max cS 10))
  refine ⟨max w308147 w601006, max w355463 (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨w333408, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max w333408 cS), ?_⟩
  intro B x w743383 Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst w034648 hmn w721042 w315701 w221876 w199998 hD0 w706330 w116903 w122121 hε0 w316566
    w134867 w726358 w240097 s
  have w823310 := hst.mono hx (le_max_left cF (max w333408 cS)) le_rfl le_rfl
  have w433855 := hst.mono hx ((le_max_left w333408 cS).trans (le_max_right cF (max w333408 cS)))
    (le_max_left w355463 (max cS 10)) le_rfl
  obtain ⟨w889606, heC, w112154, w908082, w726002, -, w890316, w695984, w923935, w213535⟩ := hF' hx w823310
  clear hF hF'
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := w889606.1
  have w787238 : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) w798747
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w787238
  clear w798747
  have w404670 : 0 < sc.T := by linarith
  have w240611 : 10 ≤ max w355463 (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max w355463 (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have w539217 : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ w857782 w240611).trans w213535
  have w420040 : 1 ≤ h := (one_le_pow₀ w857782).trans w539217
  have w767044 : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have w423507 : 0 < Θ := by linarith
  have w458178 : 0 < η := hst.w890138
  have w387727 : η ≤ 1 / 10000 := hst.step.w536597
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w350689 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have w158765 : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have w053758 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have w461382 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul w767044.ne' w404670.ne'
  have w570767 : 0 ≤ Real.log h := Real.log_nonneg w420040
  have w492727 : sc.T ≤ sc.Y := w112154.trans (w908082.trans w726002)
  have w146394 : 1 ≤ Real.log sc.Y := w053758.trans (Real.log_le_log w404670 w492727)
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.w370372.trans hst.w183412
  have w075696 : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left w146394 w143865]
  have w311977 : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.w183412
  have w438381 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have w452441 : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [w461382]; linarith) (by positivity)).trans w240097
  have w857012 : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have w702144 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul w767044.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have w060092 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le w420040 (one_le_pow₀ w857782))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := w134867.trans hst.w183412
  have hn2 : 2 ≤ sc.n := hst.step.w917391
  have w203211 := Real.log_two_gt_d9
  have w922698 : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this w203211.le (by norm_num) (by positivity)]
  obtain ⟨w064040, w910656, w594750⟩ := w078865.w797916 w857782
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have w210513 : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) w240611).trans w923935
  have w258318 : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans w210513
  have w883107 : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans w210513
  have w579674 : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans w210513)
  have w038255 : (1 : ℝ) ≤ t := le_trans (by norm_num) w579674
  have w267185 : t ^ 2 ≤ sc.T := by rw [← w064040]; exact pow_le_pow_right₀ w038255 (by norm_num)
  have w284934 : (100 : ℝ) ≤ t := le_trans (by norm_num) w579674
  have w846707 : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right w284934 w846707]
  have w342257 : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ w038255 (by norm_num)
  have w619423 : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) w579674 : (10 : ℝ) ^ 6 ≤ t) w846707]
  have w161048 : t ≤ t ^ 100 := le_self_pow₀ w038255 (by norm_num)
  have w238550 : 100 * t ^ 100 ≤ sc.T := by
    rw [← w064040]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right w284934 (pow_nonneg w846707 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ w038255 (by norm_num)
  rw [w910656] at w721042 w315701
  obtain ⟨hj1, hj2, w300777⟩ := w078865.w029587 w857782
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with w882727
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left w203211.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have w061180 : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left w053758 w438381, mul_nonneg w438381 (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have w273146 : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have w918021 : 2 * j * h₀ ≤ e := by omega
  have w100591 : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have w248750 : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right w248750 (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have w671132 : 0 ≤ w648824.v670591 sc 9 := by unfold w648824.v670591; positivity
  have w656452 : (5 : ℝ) ≤ Θ ^ (max w355463 (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have w016583 : 5 * w648824.v670591 sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right w656452 w671132) w695984
  have w824188 : o₁ sc ≤ w648824.v670591 sc 9 := by
    unfold o₁ w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hcle : w648824.w729643 sc ≤ w648824.v670591 sc 9 := by
    unfold w648824.w729643 w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w064216 : 0 ≤ o₁ sc := by unfold o₁ w648824.v670591; positivity
  have hc0 : 0 ≤ w648824.w729643 sc := by unfold w648824.w729643 w648824.v670591; positivity
  have w049992 : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) w423507.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt w049992
      _ = Θ := Real.sqrt_sq w423507.le
  have w494859 := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have w877019 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq w857012 (by linarith) w423507.le]
  have w836543 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
  have w510653 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 w404670.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have w660186 : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) w423507.le]
    have w096747 : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul w158765 w660186 w096747 (by linarith)]
  have w246865 : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg w846707 100]
  obtain ⟨hSup, w147078⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx w433855 hmn w246865
  have w626734 : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max w333408 cS) : ℕ) := by
      exact_mod_cast (le_max_right w333408 cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [w461382]; linarith
    have h3 := hst.w731378
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have w050111 : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg w423507.le 3), pow_nonneg w423507.le 3]
  have w134156 : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg w423507.le 3]
  have w351210 : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans w883107
  have w671688 : Θ ≤ sc.T := by linarith
  have w122025 : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w787238 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg w404670.le 8)]
  have w547922 : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left w539217 (by positivity)
  have w224057 : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have w092553 : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have w774835 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have w115471 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left w774835 (pow_nonneg w404670.le 6)]
  have w421401 : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right w787238 w404670.le]
  have w484820 : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg w404670.le 8]
  have w759487 : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← w064040]
    field_simp
  have w852979 : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ w038255 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) w846707]
  have w721523 : 6 * Θ ≤ U := by linarith
  have w721173 := w285604 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := w771498.w355499 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (w480636 := sc.T⁻¹) e j h₀
    w889606 (heC.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hCS))) hSup w034648 w767044 w458178
    (w078865.w129420 w458178) w100591 le_rfl w922698
    (by rw [w910656]; linarith [mul_le_mul hM hz (by linarith) w423507.le])
    w890316
    (by linarith [mul_le_mul hM hz (by linarith) w423507.le])
    (by
      have w660186 : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ w423507.le]
      have w096747 : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul w158765 (mul_le_mul_of_nonneg_left w660186 (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right w857782 (pow_nonneg w404670.le 7), pow_nonneg w404670.le 7])
    (by linarith [mul_le_mul w158765 w199998 w221876 (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have w671926 : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left w351210 w767044.le
      have w347809 := mul_le_mul_of_nonneg_left w421401 w767044.le
      have w789047 : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right w671688 (pow_nonneg w404670.le 7)]
      linarith [mul_le_mul w158765 hA w671926 (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [w910656]; linarith [pow_nonneg w846707 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    w147078 Fintype.card_pos
    (by rw [w910656]; linarith)
    (by linarith)
    hj1 hj2 w918021
  obtain ⟨s0, hs0⟩ := w721173 s
  have w828013 : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
  have w824170 : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right w828013 (pow_nonneg w404670.le 7)]
  obtain ⟨s1, hy⟩ := v568754.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left w824170 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg w423507.le 3)])
    (by
      rw [w594750, w759487]
      have w814100 : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right w814100 w116903
      have h2 := mul_le_mul_of_nonneg_right w814100 w510653
      have h3 := mul_le_mul_of_nonneg_right w852979 w510653
      linarith)
    (by
      have w537358 := w078865.w478936 w458178 (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have w500062 : (m : ℝ) * (((w771498.w355499 η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left w537358 hm0]
      have w977415 : Real.sqrt (m * (((w771498.w355499 η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right w500062 (by positivity))
      have w032394 : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right w350689 w064216,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact w004620
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 w671132,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + w648824.v670591 sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end w920300.v468098.w167928
