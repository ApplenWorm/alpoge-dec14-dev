module
public import P.M20042
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498.w361931
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743 w920300.w771498

theorem w100122 {η : ℝ} (hη : 0 < η) (w887682 : η ≤ 100⁻¹) : Real.exp (w355499 η * η) ≤ 1.9 := by
  have h1 : (w355499 η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold w355499
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (w355499 η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (w355499 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left w887682 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem w813170 {ω : v052466} {h T : ℝ} (w420040 : 1 ≤ h) (w102513 : 10 ^ 9 ≤ T) (w313106 : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : v477383.w142918 ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w646872 : T ≤ h * T := le_mul_of_one_le_left w404670.le w420040
  have w306346 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w351974 : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right w313106 w404670.le
  have w859839 : h * T ≤ (h * T) ^ 3 := le_self_pow₀ w306346 (by norm_num)
  have w944431 : T ≤ T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w847995 : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ w857782 (by norm_num)
  exact
    { w414919 := by linarith
      w890057 := by  linarith
      w163366 := by  linarith
      w252365 := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      w458423 := by rw [one_div]
      w922889 := inv_le_one_of_one_le₀ (by linarith)
      w644784 := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem w288877 {Θ k ϖ : ℝ} {w809109 c : ℕ} (hΘ : 2 ≤ Θ) (w532320 : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20)) (w845218 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * w809109 + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ w809109 * ϖ ≤ 1 := by
  have w423507 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ w809109 ≤ Θ ^ (8 * w809109 + 21) := by
    calc k * (Θ ^ 4) ^ w809109 ≤ 2 * ((Θ ^ 4) ^ w809109 * Θ ^ 20) * (Θ ^ 4) ^ w809109 := by gcongr
      _ = 2 * Θ ^ (8 * w809109 + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * w809109 + 20) := by gcongr
      _ = Θ ^ (8 * w809109 + 21) := by ring
  have hB : Θ ^ (8 * w809109 + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add w423507]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * w809109 + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ w809109 * ϖ ≤ Θ ^ (8 * w809109 + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ w845218 (by positivity)
    _ ≤ 1 := hB

theorem w757342 {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (w966832 : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w691835 : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos w423507; linarith
  have w506095 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have w155282 : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) w966832
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK w691835 w506095 (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left w155282 (sq_nonneg Θ)]

theorem w308132 {w809109 c : ℕ} {Θ : ℝ} {sc : w816080} {h η : ℝ} {M : ℕ} (w650868 : 1 ≤ Θ) (hc : 4 * w809109 ≤ c)
    (hE : w579524 c Θ sc h η M) : w579524 w809109 (Θ ^ 4) sc h η M := by
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w472762 : Θ ≤ Θ ^ 4 := le_self_pow₀ w650868 (by norm_num)
  have w926895 := w920300.w502244.w579524.mono (show w809109 ≤ c by omega) hE
  have w608183 := w920300.w502244.w579524.mono hc hE
  exact { w926895 with
    w412723 := by rw [← pow_mul]; exact w608183.w412723
    w551512 := by
      have h := w608183.w551512
      have hh : (Θ ^ 4) ^ (-(w809109 : ℝ)) = Θ ^ (-((4 * w809109 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul w423507.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    w943696 := w926895.w943696.trans w472762
    w767261 := w926895.w767261.trans w472762
    w848283 := w926895.w848283.trans w472762 }

theorem w052487 (w809109 w229224 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : w369613 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    w595523 w809109 (Θ ^ 4) w sc h η m f (w216018 Θ) (w858513 (w320304 w809109 Θ)) (w320304 w809109 Θ) (w494796 sc G (w320304 w809109 Θ))
    (w325261 (w494796 sc G (w320304 w809109 Θ))) (w171419 h Θ) (v924429 w809109 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have w285456 : (100 : ℝ) ≤ Θ := by have := F.w076532; norm_num at this; linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have w767044 : (0 : ℝ) < h := by linarith
  have w671688 : Θ ≤ sc.T := by simpa using F.w241964 1 (by omega)
  have w472762 : Θ ≤ Θ ^ 4 := le_self_pow₀ w650868 (by norm_num)
  have w134156 : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ w650868 (by norm_num))
  have w283242 : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [w134156, w423507]
  have w210513 : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ w650868 (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w053758 : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have w524755 : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.w063906, mul_le_mul_of_nonneg_left w053758 (Nat.cast_nonneg (α := ℝ) c)]
  have w667311 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have w746835 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w188328 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left w667311.le (by linarith : (0 : ℝ) ≤ Θ + 2), w285456]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.w313133
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have w463283 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.w219237, w910656]
  have w809222 : (3 : ℝ) ≤ (w320304 w809109 Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ w809109 := one_le_pow₀ (one_le_pow₀ w650868)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ w650868 (by norm_num)
    have h3 := mul_le_mul h1 h2 w423507.le (by positivity)
    linarith only [h3, F.w354613, w285456]
  have w627276 : (Θ ^ 4) ^ w809109 * Θ ^ 20 = Θ ^ (4 * w809109 + 20) := by rw [← pow_mul, ← pow_add]
  have w053627 : (w320304 w809109 Θ : ℝ) ≤ 2 * Θ ^ (4 * w809109 + 20) := w627276 ▸ F.w470813
  have w966832 : 2 * (w320304 w809109 Θ : ℝ) ≤ Θ ^ (4 * w809109 + 21) := by
    calc 2 * (w320304 w809109 Θ : ℝ) ≤ 4 * Θ ^ (4 * w809109 + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * w809109 + 20) := by gcongr; linarith
      _ = Θ ^ (4 * w809109 + 21) := by ring
  have w602379 : (w320304 w809109 Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * w809109 + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * w809109 + 21) = Θ ^ (((1000 * (4 * w809109 + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * w809109 + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul w423507.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.w241964 _ (by omega)) (by norm_num)
    linarith
  have w256607 : sc.T ^ w809109 ≤ (v924429 w809109 h Θ : ℝ) := by
    calc sc.T ^ w809109 = sc.T ^ (w809109 + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * w809109 + 10) :=
          div_le_div₀ w767044.le (F.T_pow _ (by omega))      (by positivity) (F.w241964 _ (by omega))
      _ ≤ _ := F.w115822
  have hθ : (w216018 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [w216018, Real.coe_toNNReal _ (by positivity), Real.rpow_neg w423507.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w984489 : (4 : ℝ) ≤ w494796 sc G (w320304 w809109 Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.w144903]
  have w887682 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.w551512.trans (h1.trans (inv_anti₀ (by norm_num) w285456))
  have w630804 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have w944431 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w907243 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left w630804 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.w241964 3 (by omega)) w463283 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have w706942 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left w188328 (by positivity)).trans F.w219237
  have w093057 := H.w686269 0 (Nat.zero_le _)
  rw [Real.log_pow] at w093057
  have hcc : (w809109 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : w809109 + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact w308132 w650868 (by omega) H.env
    w115822 := w256607
    w746093 := H.w746093
    w247121 := H.w247121
    w079639 := H.w079639
    ratio := w100122 F.w890138 w887682
    w870050 := by
      have w613789 : h ≠ 0 := w767044.ne'
      have w515283 : Θ ≠ 0 := w423507.ne'
      rw [hθ, w171419]; exact le_of_eq (by field_simp)
    w114276 := by
      have w376869 : (w216018 Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) w210513
      exact_mod_cast w376869
    w354613 := by exact_mod_cast w809222
    w470813 := w602379
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [w858513, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [w858513]; omega
      · simp only [w858513]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ w320304 w809109 Θ)
    w685156 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < w320304 w809109 Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    w162176 := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) w256607)
    w193262 := by rw [F.t_eq]; field_simp
    w571296 := by rw [w171419]; nlinarith only [w210513, w767044]
    w318159 := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * w809109 + 10) := le_trans (by linarith) (le_self_pow₀ w650868 (by omega))
      calc (v924429 w809109 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * w809109 + 10) := F.w318159
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, w767044]
    w144903 := w984489
    w449225 := F.w449225
    w788387 := by
      rw [w325261, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    w230822 := F.w230822
    w254356 := w288877 (by linarith) (Nat.cast_nonneg _) F.w470813 F.w230822 F.w288759 (by omega)
    m_le_n := H.w206267
    w407971 := H.w407971
    w350735 := H.w350735
    floor := by linarith only [w093057, hl, mul_le_mul_of_nonneg_right hcc w565757]
    w972412 := by
      have h2 : (w809109 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) w565757
      linarith only [H.floor, h2]
    ceil := by linarith
    w297860 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) w746835.le
      linarith
    w687568 := w706942
    w206267 := by
      have w944736 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.w378180, w944736, w472762]
    w606842 := by linarith
    w894499 := w757342 (by linarith) (by linarith) w966832
      (le_trans (by exact_mod_cast (by omega : 4 * w809109 + 21 ≤ c)) w524755)
    rat := w813170 w420040 (by have := F.w076532; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w420040 w857782) (by omega)).trans H.env.w659948)
    w772435 := inv_anti₀ w404670 w944431
    w751746 := by linarith only [w907243, sq_nonneg sc.T]
    w938639 := by
      have w534712 : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ w404670.le sc.w935568 5
      have w429335 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ w857782 (by norm_num)
      linarith only [w534712, w429335, w907243, w944431, w879478]
    w181541 := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right w650868 (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, w134156]
    w870569 := by linarith only [w706942, w910656, w944431]
    w874448 := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.w943696, w283242, w423507]
    w076401 := by
      have w836543 : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [w836543, H.w301840, this]
    w430901 := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w650868
        (by have : (0 : ℝ) ≤ w809109 := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    w185369 := H.w185369 }

theorem w538702 (w809109 w229224 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : w369613 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    w050564 w229224 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have w285456 : (100 : ℝ) ≤ Θ := by have := F.w076532; norm_num at this; linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have w667311 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have w746835 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w188328 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left w667311.le (by linarith : (0 : ℝ) ≤ Θ + 2), w285456]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.w313133
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have w463283 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.w219237, w910656]
  have w630804 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have w944431 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w907243 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left w630804 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.w241964 3 (by omega)) w463283 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have w706942 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left w188328 (by positivity)).trans F.w219237
  have w093057 := H.w686269 0 (Nat.zero_le _)
  rw [Real.log_pow] at w093057
  exact {
    w890138 := F.w890138
    w096919 := H.w407971.trans H.w350735
    w350735 := H.w350735
    w350050 := H.env.w350050
    w174030 := H.env.w174030.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
    w746093 := H.w746093
    w247121 := H.w247121
    w079639 := H.w079639
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w857782)
      linarith only [w093057, this, w746835]
    ceil := by linarith
    w297860 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) w746835.le
      linarith
    w687568 := w706942
    rat := w813170 w420040 (by have := F.w076532; have := F.w241964 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w420040 w857782) (by omega)).trans H.env.w659948)
    w751746 := by linarith only [w907243, sq_nonneg sc.T]
    w870569 := by linarith only [w706942, w910656, w944431]
    w185369 := H.w185369 }

theorem w480500 (w809109 w229224 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : w369613 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (w595523 w809109 (Θ ^ 4) w sc h η m f (w216018 Θ) (w858513 (w320304 w809109 Θ)) (w320304 w809109 Θ) (w494796 sc G (w320304 w809109 Θ))
    (w325261 (w494796 sc G (w320304 w809109 Θ))) (w171419 h Θ) (v924429 w809109 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (w050564 w229224 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨w052487 w809109 w229224 cS c₁ hc₁ c hc hm H F, w538702 w809109 w229224 cS c₁ hc₁ c hc hm H F⟩

end w920300.w771498.w361931
