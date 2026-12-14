module

public import P.M42529
public import P.M48366
public import P.M88318

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

set_option maxHeartbeats 800000 in
theorem w045752 (hH : w416668) : ∀ c₀ : ℕ, ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → w189047)
      (E : τ → ℕ) (U : ℝ),
    w362625 ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.w514595 sc (2 ^ E α) ((P α).w321324 h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.w514595 sc Q ((P α).w321324 h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : w551197 w sc (2 ^ (5 * sc.n)) ((P α).w321324 h η), w648824.w464626 ζ' := by
  intro c₀
  obtain ⟨w390472, hR⟩ := w821168 c₀
  obtain ⟨w833587, hL⟩ := w920300.w502244.w918270 hH
  refine ⟨max w390472 w833587, fun ce hce => ?_⟩
  obtain ⟨w229224, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, w234599⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max w229224 cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have w197826 : w229224 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w338353 : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w799375 : 0 < η := hN.step.w910063
  have w799847 : η ≤ 1 / 10000 := hN.step.w536597
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.w370779.w712866
  have w767044 : 0 < h := by linarith
  have w889606 : w648824.w841544 sc :=
    (hcR c w197826 Θ B x w sc h η n m τ M N e P E U w767044 w799375 (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have w285456 : (100 : ℝ) ≤ Θ := hN.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans hN.step.pow_le
  have w155282 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 (by norm_num)).trans w731313
  have w671688 : 100 * Θ ≤ sc.T := by nlinarith
  have w536155 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact w731313) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have w258325 : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have w726002 : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      have h1 := sc.ω.w654244
      rw [w713276, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.w694196 p0 hp0).1.trans (sc.w694196 p0 hp0).2
  have w306346 : sc.T ≤ h * sc.T := by nlinarith
  have w593036 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := w306346.trans (w593036.trans (hN.w370779.w406919.trans w726002))
  have w597482 : 0 < sc.Y := by linarith
  have w633068 : 0 < h * sc.T := by linarith
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have w474688 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have w441568 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 w306346
  have w226872 := hN.step.hT
  have w396579 : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have w033666 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← w033666]
    exact Real.log_le_log (by norm_num) (by linarith)
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w981415 := hN.step.w370372
  have w046852 : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left w396579 w143865
  have w367486 : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have w648054 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.w146024
  have w697155 : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at w697155
  have w404682 : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right w697155 (w474688.trans w441568)
  have w228017 : (cS : ℝ) ≤ c := by exact_mod_cast w338353
  have w213305 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right w228017 w474688).trans (mul_le_mul_of_nonneg_left w441568 (by positivity))
  have w942793 : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left w441568 (by positivity)
  have w463900 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have w027008 : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.w787621 α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have w525367 : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.w435526 α
    nlinarith [hN.w900685]
  have hU := hN.w883062
  have w354342 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right w799847 h3.le]
  have w445158 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have w033601 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have w578897 : ((w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [w355499]; exact Int.ceil_lt_add_one _
  have w215903 : Real.log 1.8 / η ≤ ((w355499 η : ℤ) : ℝ) := by rw [w355499]; exact Int.le_ceil _
  have w371724 : ((w355499 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right w578897 w799375
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have w306636 : (0 : ℝ) < ((w355499 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos w445158 w799375) w215903
  have w166420 : (0 : ℤ) ≤ w355499 η := by
    have : (0 : ℤ) < w355499 η := by exact_mod_cast w306636
    omega
  have w703382 : Real.exp (((w355499 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((w355499 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr w371724
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have w029414 : ((w355499 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr w799375.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.w206267
  have hsup := w234599 c w338353 B x w sc h η m 0 (w355499 η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.w370779 w889606 w799375 (by linarith) w166420
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.w370779.w669941)
    (w703382.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := w027008 α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.w917391
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have w356582 : Real.log 5 ≤ 3 * Real.log 2 := by
    have w734877 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← w734877]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have w116735 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.w206267
  have w643590 : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' w356582 w116735 w143865
  have w914013 : 0 ≤ Real.log (h * sc.T) := w474688.trans w441568
  have w916446 : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) w914013
  have w121045 : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg w143865 (by linarith)
  have w764914 : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have w439479 : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left w356582 w143865
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos w633068 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have w984317 : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos w404670 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have w922698 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [w463900, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [w643590, w213305, w648054, w367486]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [w463900, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [w764914, w671688, w285456]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ w146387 w376242 => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.w191144 α)).1 (2 ^ E α) ?_ ?_
    · rw [w463900]; exact hlo α
    · rw [w463900]; linarith [w525367 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [w463900]
    push_cast
    linarith [w525367 α, hN.w900685]
  · have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have w888618 : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast w146387)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log w332728 (by rw [pow_add]; exact_mod_cast w376242)
    rw [w463900] at w888618 hhi
    push_cast at w888618 hhi
    refine (hsup (P α) (hN.w191144 α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [w525367 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left w984317 (by positivity)
  · rw [w463900]; push_cast; linarith [w027008 α]
  · rw [w463900]; push_cast; linarith [w525367 α]
  · rw [w463900]; push_cast; linarith [w525367 α]
  · rw [w463900]; linarith [w525367 α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [w439479, w942793, w404682, w648054, w367486, w916446, w914013]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [w027008 α, w046852, w404682, w916446, w914013, w121045]
  · exact (hsup (P α) (hN.w191144 α)).2 (2 ^ (5 * sc.n)) w922698 hz2

end w920300.v599355.w046837
