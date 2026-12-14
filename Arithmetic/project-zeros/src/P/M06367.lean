module

public import P.M30025
public import P.M53832
public import P.M64488

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w767491

open w920300.w502244.w767491.w056442

set_option maxHeartbeats 800000 in
theorem w455049 (C : ℝ) (w591178 cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε w480636 R D z ℓ Hn w802905 A w079416 : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ w480636 → w480636 ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ w802905 → w802905 ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ w079416 → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * w480636 + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (w563522 w931005 η' S S' w878514 : ℝ),
        w563522 ≤ k * t * (D + w878514) →
        w931005 ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + w802905) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + w802905) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * w079416 + 2 * h * η * M →
        (w563522 + Real.log a * w931005 +
                 12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                   (2 * ((t : ℝ) * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                     Real.sqrt (w931092 w591178 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                 4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * w931092 w591178 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                   ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                 C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                 C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + w878514 + A * h * w079416 * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨w119097, w415848⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (w591178 + cN + w119097 + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε w480636 R D z ℓ Hn w802905 A w079416 t k M m a w154330 hΘ w731313 w112154 w421401 w125360 hhk w809222 w602379 w387727 w527486
    w984489 w918564 w845218 w434541 w862079 w116903 ho w522544 hδ hε0 w316566 hM1 w229801 w922698 w906441 w394628 w221876 w253493 w848464 w008952 w220145 w772260 w064216 w362495
    hA1 hA2 w221372 w350689 w158765
  have w982931 : (w591178 + cN + w119097 + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : w591178 + cN + w119097 + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) w982931
  clear hc
  have w285456 : (100 : ℝ) ≤ Θ := le_trans w154330 hΘ
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w404670 : 0 < T := lt_of_lt_of_le (pow_pos w423507 c) w731313
  have w141207 : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ w650868 hj
  have w619423 : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) w285456 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg w423507.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := w141207 _ hj
  set u := T ^ (1 / 3000 : ℝ) with w428303
  have hu0 : 0 < u := Real.rpow_pos_of_pos w404670 _
  have w916552 : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [w428303, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    congr 1
    ring
  have w000959 : T = u ^ 3000 := by rw [w916552]; norm_num
  have w850987 : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [w916552]; norm_num
  have w715732 : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [w916552]; norm_num
  have w018363 : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg w404670.le, w916552]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg w404670.le, w916552]; norm_num
  have w573712 : Θ ^ (w591178 + cN + w119097 + 20) ≤ u := by
    have e1 : (Θ ^ (w591178 + cN + w119097 + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (w591178 + cN + w119097 + 20)) ^ 3000 = Θ ^ ((w591178 + cN + w119097 + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := w141207 _ w982931
        _ ≤ T := w731313
        _ = u ^ 3000 := w000959
    exact (pow_le_pow_iff_left₀ (pow_nonneg w423507.le _) hu0.le (by norm_num)).1 e1
  clear w982931
  have w546130 : Θ ≤ u := le_trans (le_self_pow₀ w650868 (by omega)) w573712
  have w850548 : (100 : ℝ) ≤ u := le_trans w285456 w546130
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have w857782 : (1 : ℝ) ≤ T := by rw [w000959]; exact one_le_pow₀ hu1
  have w361062 : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans w850548 (le_self_pow₀ hu1 (by norm_num)))
  have w846707 : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos w404670 c) w421401
  have w773904 : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ w857782 (by omega : 1 ≤ c)) w421401
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← w850987]; exact w602379
  have w844882 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have w344452 : (M : ℝ) ≤ u ^ 3 := by
    rw [← w850987]; exact le_trans (le_mul_of_one_le_right (by positivity) w922698) w229801
  have w485061 : u ^ 3 ≤ T := by rw [w000959]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have w666504 : (k : ℝ) ≤ t := le_trans (le_trans hku w485061) w773904
  have w767044 : 0 ≤ h := le_trans w846707.le w125360
  set s := Real.sqrt (t : ℝ) with w333378
  have w082701 : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [w333378, ← w000959]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq w404670.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ w857782 (by omega)) w421401)
  set w374330 := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have w644138 : (w374330 : ℝ) ≤ u ^ 30 := by rw [hkp, w715732]; exact Nat.floor_le (by positivity)
  have w618824 : u ^ 30 / 4 ≤ (w374330 : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, w715732]
    linarith
  have w524821 : (0 : ℝ) < w374330 := lt_of_lt_of_le (by positivity) w618824
  have w417235 : (1 : ℝ) ≤ w374330 := by linarith
  have w094685 : (1 : ℝ) ≤ Θ ^ w591178 := one_le_pow₀ w650868
  have w396826 : Θ ^ w591178 ≤ u := le_trans (pow_le_pow_right₀ w650868 (by omega)) w573712
  have w140086 : Θ ^ w591178 * k * ϖ ≤ 1 := by
    calc Θ ^ w591178 * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w141207 _ (by omega)) (Nat.cast_nonneg _)) w845218
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := w862079
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [w333378, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := w931092 w591178 Θ M w374330 h ϖ t T with w630692
  have w032394 : err = Θ ^ w591178 * M * (w374330 * h * t * ϖ + h ^ 2 + M * w374330 ^ 2 * s ^ 3 + w374330 ^ 2 * t ^ 2 / T) := by
    rw [w630692, w931092, h32]
  have w801486 : 0 ≤ err := by
    rw [w032394]
    apply mul_nonneg (mul_nonneg (pow_nonneg w423507.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (w374330 : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg w374330) w767044) w846707.le) w845218
    have a3 : 0 ≤ (M : ℝ) * w374330 ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have w560602 : 0 ≤ (w374330 : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) w404670.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / w374330) with w032782
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨w537358, w390048⟩ := w534233 (q := Θ ^ w591178) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (w374330 : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg w423507.le _) w396826 w140086 w845218 w850548 w844882 w344452
    w578897 hku w618824 w644138 w000959 w767044 hhk w082701 hs
  rw [← w032394, ← w032782] at w537358 w390048
  set b : ℕ := max 1 ⌈w⌉₊ with w749989
  have hb1 : 1 ≤ b := le_max_left _ _
  have w055743 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have w156631 : (b : ℝ) ≠ 0 := w055743.ne'
  have w457901 : (b : ℝ) ≤ w + 1 := by
    rw [w749989, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have w631381 := Real.sqrt_nonneg (M : ℝ)
  have w822560 : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) w922698)
  have w736648 : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le w844882 w922698)
    rwa [Real.sqrt_one] at e
  have w361147 : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le w736648 w848464
  have w173479 : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left w848464 (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have w038255 : (1 : ℝ) ≤ t := le_trans w857782 w773904
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left w173479 w846707.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with w408452
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [w221876, w361147]
    exact mul_nonneg w846707.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with w197044
  have w426593 : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [w197044, Nat.cast_mul]
  have w736285 : F ≤ R₀ := by
    rw [w426593]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) w055743.le
  have w845738 : (R₀ : ℝ) ≤ F + b := by
    rw [w426593]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 w055743.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le w055743.le
      _ = F + b := by field_simp
  have w961379 : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [w408452]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, w736285, w961379, ?_, ?_⟩
  · have w307251 : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ w846707]; linarith
    have w122121 : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : w480636 ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ w857782)
    have w082289 : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one w846707]
      have : (100 : ℝ) ≤ T := le_trans w850548 (by rw [w000959]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro w563522 w931005 η' S S' w878514 w599326 w816854 w018422 w800715 w341115 hle w898539 w156420
    have w435752 : (0 : ℝ) < k * t := mul_pos (by linarith) w846707
    rw [div_le_iff₀ w435752]
    have w827834 : 1 ≤ k := by omega
    have w783453 : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le w578897 (one_le_pow₀ w650868)
      have e2 := mul_le_mul_of_nonneg_right e1 w845218
      linarith
    have w117014 : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) w387727
    have w186809 : η ≤ 1 := le_trans w527486 (Real.rpow_le_one_of_one_le_of_nonpos w650868 (by simp))
    have w440422 : (1 : ℝ) ≤ a := by exact_mod_cast w350689
    have w996628 : (a : ℝ) ≤ 2 := by exact_mod_cast w158765
    have w452287 := w018702 (c := c) (a := (a : ℝ)) w827834 w846707 w767044 hhk w845218 w783453 hε0 w316566 w064216 w362495 w117014 w186809 w650868
      (w619423 (cN + 1) (by omega)) w844882 w394628 hA1 w221372 w440422 w996628 w018422 w800715 w816854 w341115 hle w898539 w156420
    have w069535 : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have w457534 : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have w445726 : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have w262360 : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have w203211 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log w445726 (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have w139706 : Real.sqrt (M : ℝ) ≤ M := w696959 w844882
    have w199998 : R ≤ Θ * Real.sqrt M := by
      have w630804 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ w630804).1 w253493
      linarith
    have w240261 : Real.sqrt z ≤ Θ := le_trans (w696959 w922698) w906441
    have w969012 : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul w646646]
      have := mul_le_mul (mul_le_mul_of_nonneg_left w240261 w631381) w008952 (by linarith) (mul_nonneg w631381 w423507.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have w657484 : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt w844882
        rwa [Real.sqrt_one] at e
      have w155282 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ w650868
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ w650868 (by norm_num)) w631381
      have w674330 : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le w155282 w657484
      have w399631 : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left w399631 w846707.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have w674330 := mul_le_mul hρ hL w262360 (by positivity)
      have w399631 := mul_le_mul_of_nonneg_left w674330 (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have w597482 : 0 ≤ (t : ℝ) * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg w846707.le (by linarith : 0 ≤ o + 3 * w480636)
      have w739633 : 0 ≤ 20 / T := div_nonneg (by norm_num) w404670.le
      have := mul_nonneg (mul_nonneg w846707.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) w631381
      linarith
    have he₁ : Real.sqrt err / w374330 ≤ w := by
      rw [w032782, Real.sqrt_div w801486]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 w524821) (w696959 w417235)
    have he₂ : err / (w374330 * b) ≤ w := by
      have e1 : err / (w374330 * b) = w ^ 2 / b := by
        rw [w032782, Real.sq_sqrt (div_nonneg w801486 w524821.le), div_div]
      rw [e1, div_le_iff₀ w055743]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [w018363]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have w213830 : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [w018363]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have w330382 : o + 3 * w480636 ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have w674330 : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (w213830 1500 (by norm_num))
      have w399631 : w480636 ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← w000959]; exact hδ) (w213830 3000 (by norm_num))
      linarith
    have w933533 : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← w000959]
          _ ≤ _ := w213830 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have w479070 : ϖ ≤ Real.sqrt ϖ := w100844 w845218 w783453
    have w932457 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg w117014.le _
    have hso := Real.sqrt_nonneg w802905
    have w076856 : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905 := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have w128574 : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905) := by linarith
    have w669231 : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have w108631 : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [w018363, div_eq_mul_inv]
    have w275941 : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ w591178) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [w669231, ← w108631]
      exact w390048
    have w146387 := w413692 w827834 w846707 w767044 w844882 w650868 w666504 hw0 hV0 w116903 w522544 w330382 w933533 w128574 w076856 w275941
    have w600529 : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) w846707.le) w767044) hV0
    have w769049 := w145616 (c := c) w827834 w846707 w423507 w646646 (Nat.cast_nonneg R₀) w262360 w597482 hw0 he₁ he₂ w457901 hτ w146387 w076856
      (Real.sqrt_nonneg _) w600529 (w619423 (w591178 + 3) (by omega))
    have w579527 : C ≤ Θ ^ w119097 := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) w119097
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ w119097 := Nat.cast_nonneg w119097
      have w694113 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have w203289 : (1 : ℝ) ≤ F := by
      rw [w408452]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) w846707.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have w099518 : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have w615223 : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ w423507.le w546130 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans w139706 w344452
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w850548 2)
      have w560602 : u ^ 10 ≤ T := by rw [w000959]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 w631381
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := w560602
        _ ≤ t := w773904
    obtain ⟨w643367, w229907⟩ := w903224 (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) w827834 w846707 w082701 hs1 w099518
      w285456 w844882 w579527 (w619423 (w119097 + 3) (by omega)) (w619423 (w119097 + 5) (by omega)) (le_trans hku w485061) hΘ hρ
      (le_trans w203289 w736285) w440422 w996628 (by linarith) hL w615223
    have w132534 : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [w132534]
    have w845511 : (D + w878514 + A * h * w079416 * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt w802905) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + w878514) + k * t * (A * h * w079416 * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [w845511]
    linarith only [w599326, w452287, w769049, w643367, w229907]

end w920300.w502244.w767491
