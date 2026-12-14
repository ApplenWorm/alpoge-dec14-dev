import P.M89658

open NumberField

namespace w439130.w906888.w682013.v992012

private theorem w339946 (F : Type) [Field F] [NumberField F] : 0 ≤ w836812 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem v708517 {n Q V a b : ℕ} (hn : 0 < n) (w293824 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left w293824 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem w111082 : w952087 := by
  intro w664007 w472908 w694619 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨w224432, w204459, -⟩, -⟩ := w664007 h
  obtain ⟨⟨hQ, hn, w293824, hV, htU⟩, ⟨-, hpU, -⟩, w725415, -, ⟨hH, hds, w524057, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := w725415 G.r G.r_le
  have w810971 : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (v708517 hn w293824 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ w810971
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have w721042 : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans w224432
  have w011666 : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans w224432
  have w613320 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ w721042 (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ w721042 (by norm_num)).trans w613320
  have ht : (100 : ℝ) ≤ t := w011666.trans hUt
  have hK : 4 ≤ E.w969710.v533259 n * 530 := by
    unfold E.w969710.v533259
    omega
  have w304349 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have w646385 : 0 ≤ w848556 A.F := (w339946 A.F).trans w524057
  have w404670 : 0 ≤ w213190 A.F n := by unfold w213190; positivity
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have w134693 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have w632629 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans w304349
  have w711498 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, w404670, ?_, hds⟩, ⟨?_, w810971⟩, w694619 h _ ?_, fun i hi => ?_⟩
  ·
    have w748074 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast w293824) 5
    have w543909 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ w146387 (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have w269083 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ w146387
    have hX : 0 ≤ w740804 A.F + w848556 A.F + w213190 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * w213190 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (w740804 A.F + w848556 A.F + w213190 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right w748074 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (w740804 A.F + w848556 A.F + w213190 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right w543909 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * w740804 A.F + w848556 A.F + 2 * w213190 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) w204459
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold w505684
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have w522360 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast w204459
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have w802658 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have w048614 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have w342257 : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) w342257
    have w167635 : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) w342257]
    have w000344 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have w295866 : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right w134693 w632629
    have w728137 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) w802658
    refine hInt (w037123 S V U J t) (w472908 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => w694619 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold w505684
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end w439130.w906888.w682013.v992012
