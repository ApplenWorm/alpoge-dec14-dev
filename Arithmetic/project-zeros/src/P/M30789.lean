module
public import P.M01505
public import P.M75518
public import P.M92972
public import P.M49100
public import P.M29408
public import P.M45220
public import P.M03453
public import P.M34784
public import P.M67811
public import P.M43779
public import P.M00699
public import P.M47732
public import P.M41123
public import P.M96641
public import P.M35249
public import P.M98455
public import P.M34309
public import P.M69336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v468098.v811615 w920300.v468098.w167928

open Classical

set_option maxHeartbeats 800000 in
theorem w915280 (hH : w416668) : ∃ (w269188 C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {w914655 : Φ × Fin (sc.n + 1) → w189047} {k₀ : ℤ}
    {D R o ν U δ δ₁ w725258 w007838 : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    v037641 h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ w743383 →
    v599355.w737879 w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) w914655 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ w725258 → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * w725258 →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ w007838 → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * w007838 → w007838 ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ w743383 → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * w021946 (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ w743383 → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    w996456 w sc h η sc.n (Λ := Fin N × w949598 Φ (1 / 20) sc.n h₀) (fun α => w634396 η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (w725258 + sc.n * w007838 + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨w833587, C₁, C, w821773, w825991⟩ := w730213 hH
  obtain ⟨w956120, C₂, w285604⟩ := w938135 hH
  obtain ⟨w292559, w285893⟩ := w746237
  obtain ⟨cf, w363919⟩ := w011452
  obtain ⟨w725936, C₃, hSup⟩ := w520694 hH
  obtain ⟨w672361, C₄, w118614⟩ := w954998 hH
  obtain ⟨w071796, w872374⟩ := w707852 (w292559 + cf + 10 ^ 6)
  refine ⟨w833587 + w956120 + w725936 + w672361 + w071796, C₁ + C₂ + C₃ + C₄ + (w292559 + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [w821773], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := w825991 ce (by omega)
  obtain ⟨c₂, hS⟩ := w285604 ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := w118614 ce (by omega)
  obtain ⟨w319233, hF⟩ := w872374 ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + w319233 + w292559 + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x w743383 Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ w914655 k₀ D R o ν U δ δ₁ w725258 w007838 hx hSt hN hk₀ hX w094007
    w721042 w315701 w221876 w199998 hD0 w398151 w284839 w646233 w116903 w939206 w221587 w622188 w557827 w615458 w522544 hδ1 w189869 w375702 w192173 w221230 hneq he''
    w100591 hG hnn hN1 hN2 w420040 w004599 w427098 w379275 w243701
  obtain ⟨w889606, he, w347194, w597920, w726002, -, w106278, -, w671688, w112154⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := w889606.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w798747
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w798747
  have w180663 := w408135.w426590 w798747
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have w571573 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have w101576 : w743383 ≤ Θ := hSt.w183412
  have w883107 : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ w571573 (by omega)).trans w671688
  have hps := w408135.w680414 hΘ w883107
  have w167635 := w408135.w051114 w798747 hΘ w883107
  have w116539 : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w571573 hk) (by positivity)) w167635
  have w846707 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := w408135.w494423 w798747 (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add w404670]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ w571573 : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have w646872 : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans w112154
  have w429981 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w646872
  have w767044 : 0 < h := by linarith only [w429981]
  have w987284 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w429981)
  have w833826 : Real.log sc.T ≤ w743383 := w987284.trans hSt.hT
  have w108215 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log w404670 (by linarith only [w347194, w597920, w726002])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.w917391
  have w075696 : (sc.n : ℝ) ≤ w743383 := w408135.w033033 (by linarith only [w180663, w108215]) (by positivity) hSt.w370372
  have w621878 := w408135.w033033 (by linarith only [w180663, w987284]) (by positivity) hSt.w731378
  push_cast at w621878
  have w177481 : C * 10 ^ 7 ≤ sc.n := by
    linarith only [w621878, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) w319233, Nat.cast_nonneg (α := ℝ) w292559,
      Nat.cast_nonneg (α := ℝ) cf]
  have w718580 : (w292559 : ℝ) + cf ≤ sc.n := by
    linarith only [w621878, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) w319233]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.w890138
  have w932457 : η ≤ 1 / 10000 := hSt.step.w536597
  have w289208 : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := w004599.trans w101576
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have w673740 := w408135.w780865 Φ sc.n
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have w747603 : (eq : ℝ) * Real.log 2 ≤ Θ := w192173.trans w101576
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [w821773]
  have w324854 := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := w408135.w222490 hK0 (mul_nonneg (by positivity) w324854) hsr w379275
  have w428549 := Real.sqrt_nonneg η
  have w750954 : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (w408135.w222490 hK0 (mul_nonneg (by positivity) (add_nonneg w522544 w428549)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact w243701)).1
  have w121756 : 0 ≤ o₁ sc := Real.rpow_nonneg w404670.le _
  have w798350 : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := w408135.w123167 w798747 hΘ w883107
  have w192218 : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have w923935 : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using w116539 1 (by norm_num)
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w592655 : (sc.n : ℝ) ≤ Θ := w075696.trans w101576
  have w831305 : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (w180663.trans w108215) w143865, hSt.w370372, w101576]
  have w589689 : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [w177481, w821773, w592655]
  have w957931 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) w798747
  have w070093 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w691835 : Real.log sc.T ≤ Θ := w833826.trans w101576
  have w387727 : η ≤ 1 := by linarith only [w932457]
  have w751428 := w408135.w151269 hη.le w387727
  have w966046 : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [w522544, w189869, w428549]
  have w887682 : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine w751428.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (w751428.trans (by linarith only [w522544, w189869])) (le_mul_of_one_le_left w966046 (by linarith only [hn2]))
  have w163326 : o₁ sc ≤ η := w408135.w416729 hη w289208 w121756 w798350
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    w408135.w881319 w571573 (by linarith only [hn2]) (by positivity) hP w121756 w798350
  have w594065 : o₁ sc ≤ 1 := by linarith only [w163326, w387727]
  have w998374 : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨w239942, w161208, w039229⟩ := w408135.w902453 Φ sc.n h₀ w420040
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX w094007 w721042 w315701 w221876 w199998 hD0 w398151
    w116903 w939206 w522544 hδ1 w189869 w375702 w221587 w557827 w615458 w192173 w221230 he'' w100591
  have w054813 : ((2 ^ (h₀ + 1) * Fintype.card (w386538 Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [w673740, pow_succ]; exact w408135.w479184 hΘ (by positivity) hP (by positivity) hM w143865 w592655
  have w067340 := w456370.pow (j := 40) hx (by norm_num) w054813
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have w971042 : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [w721042, w116539 20 (by norm_num), pow_nonneg w192218 20]
  have w113367 : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [w315701, pow_nonneg w192218 20]
  have w831166 : 0 ≤ (w021946 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [w821773]) w767044.le) (by positivity)) (by positivity)) (by linarith only [w622188]))
  have w673815 : (w021946 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) ≤ h * Θ ^ 40 := by
    rw [w408135.w715980, w408135.w422861, w673740]
    exact w408135.v560712 hΘ w821773 w177481 w592655 (by positivity) hM w767044.le hD0 w398151 w622188 w615458
  have w787560 : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) w116903) (mul_nonneg (by norm_num) (Real.rpow_nonneg w404670.le _))
  have w457661 : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := w408135.w316994 w798747 hΘ w883107 w116903 w939206
  have w460233 : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have w331152 : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := w408135.w759922 hP1 hKs
  have w519181 : e'' ≤ eq := by omega
  have w242328 : (e'' : ℝ) * Real.log 2 ≤ w743383 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w519181) (Real.log_nonneg one_le_two)) w192173
  obtain ⟨e', w083123, w772279, s₂, hA₂⟩ := hS hx w067340 (fun α => w437411 hN α) le_rfl w971042 w113367
    (by positivity) le_rfl w831166 w673815 w787560 w457661 w460233 w331152 w242328 (by omega) w427098 s₁
  have w325567 : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, w772279]
  have w948037 : e' ≤ eq := le_trans w083123 w519181
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w948037) (Real.log_nonneg one_le_two)
  have w190203 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have w588965 := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [w315701, htT, w691835, w923935, pow_nonneg w192218 20, pow_nonneg w192218 40, w846707]))
  have w789554 : sc.e ≤ (sc.T ^ w292559)⁻¹ := he.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by omega)))
  have w634981 : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) w325567)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have w922698 : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have w969836 : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.w917391 hneq)
    linarith only [mul_le_mul w969836 w667311.le (by norm_num) (Nat.cast_nonneg eq)]
  have w145137 : (Fintype.card (w386538 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (w386538 Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [w673740]
  have hct := w408135.w130284 hΘ (by positivity) hM w143865 w592655 (by positivity) hP w190203 w747603
  have w297175 : (Fintype.card (w386538 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [w145137]; linarith only [hct, w116539 110 (by norm_num), w846707]
  have w990578 : (Fintype.card (w386538 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans w297175 (by linarith only [htT, w846707])
  have w937202 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [w116539 160 (by norm_num), htT, w846707]
  have hdk := w408135.w614456 hΘ (by positivity) hP w831166 w673815 w429981 (w116539 41 (by norm_num))
  have w774704 : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, w846707, w070093]) w767044.le
  have w732115 : 2 ^ h₀ * ((w021946 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have w966046 : 0 ≤ 2 ^ h₀ * ((w021946 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg w831166 w767044.le)
    linarith only [hdk, w774704, w966046]
  have w908310 : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, w747603, w691835, w721042, w923935, w116539 20 (by norm_num), w116539 40 (by norm_num), w846707]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have w960916 : (w292559 : ℝ) ≤ Θ := by linarith only [w718580, w592655, Nat.cast_nonneg (α := ℝ) cf]
  have w728137 : ((w292559 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((w292559 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [w960916, hh₀, hΘ]) w691835 w662980 (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have w274091 : 3 * sc.n * Real.log sc.Y + (w292559 + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.w370372, w101576, w728137, w721042, w923935, w116539 20 (by norm_num), w116539 40 (by norm_num), w116539 2 (by norm_num), w846707]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [w315701, w691835, w923935, pow_nonneg w192218 20, pow_nonneg w192218 40, w846707]
  obtain ⟨s₃, w122372⟩ := w285893 w889606 w789554 w588965.1 (fun α => w815488 h₀ (fun x => w437411 hN x) α)
    hN.h_pos hN.w879364 w420040 w634981 hqz w922698 w588965.2 w297175 w106278 w937202 w990578 w732115 w908310 w274091 hUt s₂
  have w489038 := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.w625377]) le_rfl
    (by linarith only [w315701, w691835, w923935, pow_nonneg w192218 20, pow_nonneg w192218 40, w846707, w662980])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by omega)))
  have w376869 : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have w833470 : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [w376869]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) w325567) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left w667311.le w143865, w143865]
  have w162504 : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [w376869]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left w667311.le w143865, w143865]
  have w216720 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right w180663 w662980]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [w998374, hq, w662980, mul_le_mul_of_nonneg_left w667311.le w143865]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have w549862 : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have w391614 : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [w391614, w325567]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left w216720 (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have w624816 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ w571573) hN1
  have w061437 : 1 ≤ N := by exact_mod_cast w624816
  have w549564 : (Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right w161208 w190203
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ w571573 (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg w404670.le (1 / 10 ^ 5 : ℝ)]
  have w744165 : (N * Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact w408135.w408590 w857782 (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) w190203) w549564
  have w690640 : (N * Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans w744165 (by linarith only [htT, w846707])
  have w790653 : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w903638 : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ w857782
    linarith only [w116539 160 (by norm_num), htT, w846707, this, w957931]
  have w688751 : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := w408135.w130127 hΘ w857782 hN1
  have w368922 : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) w121756
  have w509040 : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := w408135.w786661 hP1 hη.le w887682 hKs hsr hKr w594065
  have w414375 : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) w787560) (Real.rpow_nonneg w404670.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr w404670.le))
  have w346570 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    w408135.w935031 w798747 hΘ w883107 w787560 w457661
  have w254702 := w505315.w602040 w889606 w429981 hSt.w890138 (hSt.step.w536597.trans_eq (by norm_num)) w368922 s₃
  have w229907 : (Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [w592655, w571573]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [w589689]) h3]
    linarith only [w161208, e1, e2]
  have w841986 := w408135.w225675 w798747 hΘ hps htT w624816 hN2 (Nat.cast_nonneg _) w229907 w143865
    (by linarith only [w831305, hΘ]) w368922 w509040 w414375 w346570 w662980 w691835
  have hlg := w408135.w155355 w798747 w646872
  have w337848 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le w429981 (one_le_pow₀ w857782))
  have w160583 : (N : ℝ) * (2 ^ h₀ * ((w021946 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have w966046 : 0 ≤ 2 ^ h₀ * ((w021946 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg w831166 w767044.le)
    refine w408135.w604734 w857782 (Nat.cast_nonneg _) w790653 w966046 ?_ w337848 hlg
    have w415140 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, w846707]
    calc _ ≤ (2 ^ h₀ * ((w021946 (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg w966046 w404670.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk w404670.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w415140 w767044.le) w404670.le
      _ = h * sc.T ^ 2 := by ring
  have w695499 : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le w239942 (by linarith only [w143865])
    have := mul_nonneg w368922 (Real.sqrt_nonneg (Fintype.card (w949598 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, w414375]
  have w092238 : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, w747603, w691835, w721042, w923935, w116539 20 (by norm_num), w116539 40 (by norm_num), w846707]
  have w310917 : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [w718580, w592655, Nat.cast_nonneg (α := ℝ) w292559]
    have w836655 : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) w691835 w662980 (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.w370372, w101576, w836655, w721042, w923935, w691835, w116539 20 (by norm_num), w116539 40 (by norm_num),
      w116539 2 (by norm_num), w846707]
  have w259630 : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [w315701, w691835, w923935, pow_nonneg w192218 20, pow_nonneg w192218 40, w846707, w662980]
  have w240912 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have w944431 : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this w944431
  haveI := w124059 (r := sc.n) w420040
  haveI : Nonempty (w949598 Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', w445722⟩ := w363919 (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (w725258 + sc.n * w007838 + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    w889606 hef w489038.1 (fun α => w503337 hSt.w890138 (hSt.step.w536597.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos w833470 hqz w922698 w489038.2 w162504 w549862 w106278 w061437 w744165 w690640 w790653 w903638 w688751 w841986 w160583 w695499 w092238 w310917 w259630
    (by rw [w408135.w715980, w408135.w422861, w673740]
        exact w408135.w434919 hP1 w624816 hM1 hn2 w821773 w767044 hD0 w646233 w284839 w622188 w039229 w337848 w240912)
    (w408135.w181185 w624816 w239942 hn2 (by exact_mod_cast hneq) w190203 (by linarith only [mul_le_mul_of_nonneg_left w437485.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      w368922 w509040 w414375 w346570 w180663 hnn)
    (w408135.w503165 w798747 hΘ w883107 w624816 w116903)
    (w408135.w240204 hK0 hP1 hη.le w887682 hsr w121756 hOr) s₃ w254702
  have w220836 : o₁ sc ≤ Real.sqrt η := w163326.trans w751428
  have w339052 : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', w004620 ?_ ?_ (w445722 _ (w122372 _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ w571573 (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ w571573 (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ w571573 (by norm_num)
    linarith only [a1, a2, a3, w339052, w691835, pow_nonneg w192218 499]
  · rw [pow_succ]
    exact w408135.w716205 hK0 hP1 w522544 hη.le w387727 w121756 w220836

end w920300.v468098.w784141
