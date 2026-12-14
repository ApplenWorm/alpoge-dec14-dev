module
public import P.M09698
public import P.M30107
public import P.M38689

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w125510

open w883580 w357961 w357961.w080701 w903466 w920300.Filter

theorem w325326 (g : w566519) {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) :
    w849085 m (w437361 g i₀ kl w202795 α) := by
  refine ⟨fun j => w920300.Filter.w482768.w172724 i₀ kl w202795 α j, ⟨1, fun j μ => w920300.Filter.w482768.w808114 i₀ kl w202795 α j μ⟩, ?_,
    fun j hj => funext fun μ => w920300.Filter.w482768.w572250 i₀ kl w202795 α hj μ⟩
  intro j μ
  unfold w437361
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
  · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by
      rcases h1 with h | h
      · exact Or.inl ⟨h.1, by omega⟩
      · exact Or.inr ⟨h.1, by omega⟩
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    exact bot_le

theorem w376608 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (w789783 : i₀ + w202795 ≤ g.K) (α : w536022 κ m) :
    g.w616240 (w437361 g i₀ kl w202795 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [w920300.Filter.w482768.w065870 i₀ kl w202795 α j i hμ, w920300.Filter.w482768.w065870 i₀ kl w202795 α j i hμ']
  · unfold w437361
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (by have := Finset.mem_Ico.1 hi; omega)) _
    · rfl

theorem w513017 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (w794563 : kl ≤ i₀) (α : w536022 κ m) (j : ℕ) (μ : ℝ)
    (w713276 : w437361 g i₀ kl w202795 α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + w202795)), μ ∈ g.w158275 i := by
  by_contra h
  push Not at h
  apply w713276
  unfold w437361
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · refine Set.indicator_of_notMem (h i ?_) _
    rw [show i₀ - kl + (kl + w202795) = i₀ + w202795 by omega]
    exact hi
  · rfl

theorem w570447 {ε : ℝ} (hε : 0 < ε) (w316566 : ε ≤ 1) :
    ∃ q₀ : ℕ, q₀.Prime ∧ 3 / ε < q₀ ∧ (q₀ : ℝ) ≤ 8 / ε := by
  have hn : ⌈3 / ε⌉₊ ≠ 0 := by
    have : 0 < 3 / ε := by positivity
    exact (Nat.ceil_pos.2 this).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
  refine ⟨p, hp, lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt), ?_⟩
  have h1 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℝ) := by exact_mod_cast hle
  have h2 : (⌈3 / ε⌉₊ : ℝ) < 3 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h4 : 8 / ε = 6 / ε + 2 * (1 / ε) := by ring
  have h5 : 6 / ε = 2 * (3 / ε) := by ring
  linarith

theorem w777423 {ε η T : ℝ} {q₀ kl w202795 : ℕ} (hε : 0 < ε) (w316566 : ε ≤ 1 / 10) (hη : 0 < η)
    (w387727 : η ≤ 1 / 10) (hT : 100 ≤ T) (hq : 3 / ε < q₀) (w794563 : kl = ⌈Real.log ε⁻¹ / η⌉₊)
    (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) :
    Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have w308160 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hε, by linarith⟩)
  have w171090 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
    rw [w794563]; exact Nat.ceil_lt_add_one (div_nonneg w308160 hη.le)
  have w550424 : (w202795 : ℝ) < Real.log 2 / η + 1 := by
    rw [w407437]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hsum : ((kl + w202795 : ℕ) : ℝ) * η ≤ Real.log (2 / ε) + 1 / 5 := by
    push_cast
    have e1 : (kl : ℝ) * η ≤ Real.log ε⁻¹ + η := by
      have := mul_le_mul_of_nonneg_right w171090.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have e2 : (w202795 : ℝ) * η ≤ Real.log 2 + η := by
      have := mul_le_mul_of_nonneg_right w550424.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have w694113 : Real.log (2 / ε) = Real.log 2 + Real.log ε⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
    rw [w694113]
    linarith
  have w589637 : Real.exp (1 / 5) ≤ 123 / 100 := by
    have h5 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have hb : Real.exp (1 / 5) ^ 5 ≤ (123 / 100 : ℝ) ^ 5 := by
      rw [h5]; norm_num at he ⊢; linarith
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 hb
  calc Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log (2 / ε) + 1 / 5) := Real.exp_le_exp.2 hsum
    _ = 2 / ε * Real.exp (1 / 5) := by rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ 2 / ε * (123 / 100) := mul_le_mul_of_nonneg_left w589637 (by positivity)
    _ ≤ 3 / ε * (1 - 1 / T) := by
        have h1 : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
        have h2 : 2 / ε * (123 / 100) = 3 / ε * (246 / 300) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ q₀ * (1 - 1 / T) := by
        have h1 : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
        exact mul_le_mul_of_nonneg_right hq.le (by linarith)

theorem w918485 {T p : ℝ} (hT : 100 ≤ T) (hp0 : 0 ≤ p) (hp : p ≤ (T ^ 28)⁻¹) :
    w176568 p (4 * T) ≤ (T ^ 6)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have w802658 : 0 < i := inv_pos.2 w404670
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ w404670.ne'
  have hp' : p ≤ i ^ 28 := by rw [hi, inv_pow]; exact hp
  have w843367 : p ≤ 1 / 2 := hp'.trans (by
    have : i ^ 28 ≤ i := pow_le_of_le_one w802658.le (by linarith) (by norm_num)
    linarith)
  have hb := w920300.v476208.w771270.w793101 hp0 w843367
  have hs : Real.sqrt p ≤ i ^ 14 := by
    calc Real.sqrt p ≤ Real.sqrt ((i ^ 14) ^ 2) := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hp')
      _ = i ^ 14 := Real.sqrt_sq (by positivity)
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (i ^ 6) ^ 2 := by
    have h1 : p * (4 * T) ≤ i ^ 28 * (4 * T) := mul_le_mul_of_nonneg_right hp' (by positivity)
    have h2 : i ^ 28 * (4 * T) = 4 * i ^ 27 := by
      calc i ^ 28 * (4 * T) = 4 * i ^ 27 * (T * i) := by ring
        _ = 4 * i ^ 27 := by rw [hTi, mul_one]
    have h3 : i ^ 27 ≤ i ^ 14 := pow_le_pow_of_le_one w802658.le (by linarith) (by norm_num)
    have h4 : i ^ 14 = i ^ 12 * i ^ 2 := by ring
    have h5 : i ^ 2 ≤ 1 / 10000 := by nlinarith
    have w911673 : (i ^ 6) ^ 2 = i ^ 12 := by ring
    have h7 : 0 ≤ i ^ 12 := by positivity
    rw [w911673]
    nlinarith
  unfold w176568
  calc Real.sqrt (Real.binEntropy p + p * (4 * T)) ≤ Real.sqrt ((i ^ 6) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = i ^ 6 := Real.sqrt_sq (by positivity)
    _ = (T ^ 6)⁻¹ := by rw [hi, inv_pow]

theorem w336849 {T M f : ℝ} (hT : 100 ≤ T) (w646646 : 0 ≤ M) (hM : M ≤ T) (w029106 : 0 ≤ f)
    (hf : f ≤ (T ^ 6)⁻¹) :
    Real.sqrt M * (50 * ((4 * T) ^ (3 + 1))⁻¹) + M * (20 * ((4 * T) ^ (3 + 1))⁻¹ + 20 * f) ≤ (T ^ 2)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have w802658 : 0 < i := inv_pos.2 w404670
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ w404670.ne'
  have w630804 : Real.sqrt M ≤ T := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq w404670.le
  have he : ((4 * T) ^ (3 + 1))⁻¹ = i ^ 4 / 256 := by
    rw [hi, mul_pow, mul_inv, inv_pow]; norm_num; ring
  have hf' : f ≤ i ^ 6 := by rw [hi, inv_pow]; exact hf
  rw [he, show (T ^ 2)⁻¹ = i ^ 2 by rw [hi, inv_pow]]
  have h1 : Real.sqrt M * (50 * (i ^ 4 / 256)) ≤ T * (50 * (i ^ 4 / 256)) :=
    mul_le_mul_of_nonneg_right w630804 (by positivity)
  have h2 : M * (20 * (i ^ 4 / 256) + 20 * f) ≤ T * (20 * (i ^ 4 / 256) + 20 * i ^ 6) := by
    apply mul_le_mul hM (by linarith) (by positivity) w404670.le
  have h3 : T * (50 * (i ^ 4 / 256)) + T * (20 * (i ^ 4 / 256) + 20 * i ^ 6) =
      (T * i) * (70 / 256 * i ^ 3 + 20 * i ^ 5) := by ring
  rw [hTi, one_mul] at h3
  have h4 : 70 / 256 * i ^ 3 + 20 * i ^ 5 ≤ i ^ 2 := by
    have a1 : i ^ 3 = i ^ 2 * i := by ring
    have a2 : i ^ 5 = i ^ 2 * (i * i * i) := by ring
    have a3 : i * i * i ≤ 1 / 1000000 := by
      have : i * i ≤ 1 / 10000 := by nlinarith
      nlinarith
    have w560602 : 0 ≤ i ^ 2 := by positivity
    rw [a1, a2]
    nlinarith
  linarith

theorem w850281 {T e o H : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹)
    (ho : o ≤ (T ^ 2)⁻¹) (w152520 : 0 ≤ H) (hH : H ≤ T ^ 2) :
    2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt H)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have w857782 : (1296 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (1296 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have w404670 : 0 < T := by linarith
  set s : ℝ := Real.sqrt T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 w404670
  have hss : s * s = T := Real.mul_self_sqrt w404670.le
  have w037659 : 36 ≤ s := by
    rw [hs]; calc (36 : ℝ) = Real.sqrt (36 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by norm_num; linarith)
  have w944985 : Real.sqrt H ≤ T := by
    calc Real.sqrt H ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt hH
      _ = T := Real.sqrt_sq w404670.le
  have w944431 : (T ^ 2)⁻¹ = 1 / (s * s * (s * s)) := by rw [← hss]; ring
  have w660186 : 2 * o + 2 * e * Real.sqrt H ≤ (2 / s) ^ 2 := by
    have h1 : 2 * e * Real.sqrt H ≤ 2 * (T ^ 2)⁻¹ * T := by
      have := mul_le_mul he w944985 (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    have h2 : 2 * (T ^ 2)⁻¹ * T = 2 / (s * s) := by rw [← hss]; field_simp
    have h3 : (T ^ 2)⁻¹ ≤ 1 / (s * s) := by
      rw [w944431]; apply one_div_le_one_div_of_le (by positivity); nlinarith
    have h4 : (2 / s) ^ 2 = 4 / (s * s) := by field_simp; ring
    rw [h4]
    have h5 : 2 * o ≤ 2 / (s * s) := by
      have : 2 / (s * s) = 2 * (1 / (s * s)) := by ring
      rw [this]; linarith
    have w911673 : 4 / (s * s) = 2 / (s * s) + 2 / (s * s) := by ring
    linarith
  have hsq : Real.sqrt (2 * o + 2 * e * Real.sqrt H) ≤ 2 / s := by
    calc Real.sqrt (2 * o + 2 * e * Real.sqrt H) ≤ Real.sqrt ((2 / s) ^ 2) := Real.sqrt_le_sqrt w660186
      _ = 2 / s := Real.sqrt_sq (by positivity)
  have w681963 : e ≤ 1 / s := by
    refine he.trans ?_
    rw [w944431]; apply one_div_le_one_div_of_le hs0; nlinarith
  have hL : 2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt H)) ≤ 6 / s := by
    have : 6 / s = 2 * (1 / s + 2 / s) := by ring
    rw [this]; linarith
  refine hL.trans ?_
  have hq : T ^ (-((1 / 3 : ℝ) ^ 5)) = s⁻¹ * T ^ ((1 : ℝ) / 2 - (1 / 3 : ℝ) ^ 5) := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]; ring_nf
  rw [hq, div_eq_mul_inv, mul_comm 6]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs0.le)
  have w428469 : T ^ ((1 : ℝ) / 4) ≤ T ^ ((1 : ℝ) / 2 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine le_trans ?_ w428469
  have w911673 : (6 : ℝ) ^ 4 ≤ (T ^ ((1 : ℝ) / 4)) ^ 4 := by
    have w033666 : (T ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    rw [w033666]; linarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 w911673

end w920300.w125510
