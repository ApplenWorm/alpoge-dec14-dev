module

public import P.M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w092432 (a : ℝ) (ha : 0 ≤ a) (cH d w908345 w066321 c' w229224 w402844 : ℕ) (w896681 : ℝ) (w410505 : 1 ≤ w896681) (w251034 : 2 ≤ w908345)
    (w034648 : w402844 ≤ w908345) (hcR : w229224 = w402844 + 8) (w797648 : w229224 ≤ c') (w112154 : 5 * w908345 * w896681 + 1 ≤ w066321) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ w809109 Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * w896681 * max w809109 1 ≤ Z →
      Z ^ (10 * (w908345 + w066321) + 100) ≤ h ∧ (Z ^ w908345) ^ 20 ≤ T ∧ (Z ^ w908345) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ w908345) ^ (w229224 + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ w908345) ^ w229224)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ w908345 ∧ 1 ≤ h * x * Z ^ w908345 ∧ (h * x * Z ^ w908345) ^ c' ≤ lo ∧
      (h * x * Z ^ w908345 * Z ^ w908345) ^ c' ≤ Λ ∧ h * x * (Z ^ w908345) ^ (c' + 1) ≤ Real.exp ((Z ^ w908345) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ w908345 ∧ Z ^ 2 * Real.exp (((Z ^ w908345) ^ 5) ^ w896681 * w896681) ≤ Real.exp (Z ^ w066321) ∧
      w896681 * max w809109 1 * (Z ^ w908345) ^ 2 * (10 * (((Z ^ w908345) ^ w229224)⁻¹ * (Z ^ w908345) ^ 2)) ≤ ((Z ^ w908345) ^ w402844)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ w908345) ^ c' ≤ β₁ ∧ (Z ^ w908345) ^ w229224 ≤ β₁ ∧ (β₁ * Z ^ w908345) ^ w229224 ≤ lo ∧ (β₁ * Z ^ w908345) ^ w229224 ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ w908345) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (w908345 + w066321) + 100 + w908345 * (c' + 2) + 20 * w908345 + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * w908345 * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ w809109 Z hx w254762 w350331 hlo hΛ w726002 hY w859824 w459613 w533373
  have w709511 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have w996984 : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have w461379 : 10 ≤ Z := by linarith
  have w081952 : 1 ≤ Z := by linarith
  have w019127 : 0 < Z := by linarith
  have hZne : Z ≠ 0 := w019127.ne'
  have w271772 : w908345 ≠ 0 := by omega
  have w485425 : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := w459613
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have w601026 : c' ≤ c := by omega
  have w857782 : 1 ≤ T := le_trans (one_le_pow₀ hx1) w254762
  have w404670 : 0 < T := by linarith
  have w977229 : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) w254762
  have hZT : ∀ n : ℕ, n ≤ 10 * (w908345 + w066321) + 100 + w908345 * (c' + 2) + 20 * w908345 + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ w019127.le w485425 n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := w977229 _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have w273143 : T ≤ T ^ c := le_self_pow₀ w857782 (by omega)
  have w570205 : T ≤ h := le_trans w273143 w350331
  have w420040 : 1 ≤ h := le_trans w857782 w570205
  have w767044 : 0 < h := by linarith
  have w306346 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w597920 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ w306346 hm) hlo
  have w319401 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ w306346 hm) hΛ
  have w658129 : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right w767044.le w857782
    have h2 := w597920 1 (by omega)
    rw [pow_one] at h2
    linarith
  have w722820 : 1 ≤ Y := by linarith
  have w597482 : 0 < Y := by linarith
  have w922451 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w692140 : 0 ≤ Real.log Y := Real.log_nonneg w722820
  have hKc : (0 : ℝ) ≤ (K : ℝ) * w908345 * (c' + 1) := by positivity
  have w031107 : 0 ≤ B' := by rw [hB']; positivity
  have w036682 : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have w931515 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have w203211 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl w031107
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have w985095 : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log w019127 w485425
      _ = K * Real.log x := by rw [Real.log_pow]
  have w146394 : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) w922451)
  have w570767 : Real.log h ≤ Real.log Y := Real.log_le_log w767044 w658129
  have hZW : Z ≤ Z ^ w908345 := le_self_pow₀ w081952 w271772
  have w537358 : 1 ≤ Z ^ w908345 := le_trans w081952 hZW
  have w547309 : 0 < Z ^ w908345 := by linarith
  have hxW : x * Z ^ w908345 ≤ T := by
    calc x * Z ^ w908345 ≤ Z * Z ^ w908345 := mul_le_mul_of_nonneg_right w859824 w547309.le
      _ = Z ^ (w908345 + 1) := (pow_succ' Z w908345).symm
      _ ≤ T := hZT _ (by omega)
  have w409109 : x * Z ^ w908345 * Z ^ w908345 ≤ T := by
    calc x * Z ^ w908345 * Z ^ w908345 ≤ Z * Z ^ w908345 * Z ^ w908345 := by gcongr
      _ = Z ^ (2 * w908345 + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ w908345) ^ (c' + 1) ≤ Real.exp ((Z ^ w908345) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ w908345) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have w736493 : Z ≤ (Z ^ w908345) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ w081952 (Nat.mul_ne_zero w271772 (by norm_num))
    have w230147 : ((c' + 1 : ℕ) : ℝ) * ((w908345 : ℝ) * Real.log Z) ≤
        (K : ℝ) * w908345 * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((w908345 : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * w908345) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * w908345) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left w985095 (by positivity)
        _ = (K : ℝ) * w908345 * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * w908345 * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) w922451
    push_cast at w230147 ⊢
    linarith [w570767, w146394, w230147, hS, w036682, w859824, w736493]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one w019127.le).le
  have w450505 : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) w922451
    linarith [w146394, w036682, w859824]
  have w636037 : Z ^ 2 ≤ Z ^ w908345 := pow_le_pow_right₀ w081952 w251034
  have hV : ((Z ^ w908345) ^ 5) ^ w896681 = Z ^ ((w908345 : ℝ) * 5 * w896681) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul w019127.le]
    congr 1
    push_cast
    ring
  have w417435 : (2 : ℝ) ≤ w908345 := by exact_mod_cast w251034
  have w594700 : Z ^ 2 ≤ ((Z ^ w908345) ^ 5) ^ w896681 := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le w081952
    push_cast
    linarith [mul_le_mul w417435 w410505 zero_le_one (by positivity : (0 : ℝ) ≤ w908345)]
  have w483074 : Z * ((Z ^ w908345) ^ 5) ^ w896681 ≤ Z ^ w066321 := by
    rw [hV, ← Real.rpow_natCast Z w066321]
    calc Z * Z ^ ((w908345 : ℝ) * 5 * w896681) = Z ^ ((w908345 : ℝ) * 5 * w896681 + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (w066321 : ℝ) := Real.rpow_le_rpow_of_exponent_le w081952 (by linarith)
  have w879986 : 10 * w896681 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) w533373
  have hcM : 10 * w896681 * max w809109 1 ≤ (Z ^ w908345) ^ 4 :=
    le_trans w533373 (le_trans hZW (le_self_pow₀ w537358 (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have w112515 : 0 < Real.exp 1 * Z := by positivity
  have w021823 : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ w908345) ^ c' ≤ β₁ := by
    intro β₁ w195375
    refine le_trans ?_ w195375
    rw [le_div_iff₀ w112515]
    calc (Z ^ w908345) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ w908345) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (w908345 * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left w908345 (Nat.le_add_right c' 2); omega)
      _ ≤ h := w570205
      _ ≤ h * x := le_mul_of_one_le_right w767044.le hx1
  refine ⟨(hZT _ (by omega)).trans w570205, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left w908345 (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ w195375 w117257 => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := w977229 _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left w908345 (show w402844 + 8 + 2 ≤ c' + 2 by omega); omega)).trans w273143)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left w908345 (show w402844 + 8 ≤ c' + 2 by omega); omega)).trans w273143)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w601026)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil w450505 w692140 (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg w019127.le (sub_nonneg.mpr w081952)]
      _ ≤ Z ^ w908345 := w636037
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w420040 hx1) w537358
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (w597920 c' w601026)
    calc h * x * Z ^ w908345 = h * (x * Z ^ w908345) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW w767044.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (w319401 c' w601026)
    calc h * x * Z ^ w908345 * Z ^ w908345 = h * (x * Z ^ w908345 * Z ^ w908345) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left w409109 w767044.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ w908345) ^ 5) ^ w896681 * w896681)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ w908345) ^ 5) ^ w896681 * w896681) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ w908345) ^ 5) ^ w896681 * w896681) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ w066321) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ w908345) ^ 5) ^ w896681 := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - w896681 - 1 by linarith) hV0, w483074, w594700]
  · have hp0 : 0 < (Z ^ w908345) ^ w402844 := by positivity
    have w336380 : 0 < (Z ^ w908345) ^ 4 := by positivity
    calc w896681 * max w809109 1 * (Z ^ w908345) ^ 2 * (10 * (((Z ^ w908345) ^ (w402844 + 8))⁻¹ * (Z ^ w908345) ^ 2))
        = (10 * w896681 * max w809109 1) / (Z ^ w908345) ^ 4 * ((Z ^ w908345) ^ w402844)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ w908345) ^ w402844)⁻¹ := by
          gcongr; exact (div_le_one w336380).mpr  hcM
      _ = ((Z ^ w908345) ^ w402844)⁻¹ := one_mul _
  · have w814361 : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have w869705 : 0 < β₁ := lt_of_lt_of_le w814361 w195375
    have w018990 : β₁ * Z ^ w908345 ≤ h * T := by
      calc β₁ * Z ^ w908345 ≤ h * x * Z ^ w908345 := by gcongr
        _ = h * (x * Z ^ w908345) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     w767044.le
    refine ⟨w021823 β₁ w195375, le_trans (pow_le_pow_right₀ w537358 w797648) (w021823 β₁ w195375),
      le_trans (pow_le_pow_left₀ (by positivity) w018990 _) (w597920 _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) w018990 _) (w319401 _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le w420040
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ w908345) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ w081952 (Nat.mul_ne_zero w271772 (by omega))
        _ ≤ _ := hP

end w920300.w953319
