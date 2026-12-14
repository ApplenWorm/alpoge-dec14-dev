module
public import P.M04190
public import P.M49389

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w400656
open MvPolynomial

theorem w178685 (M : ℝ) (n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    1 ≤ M ^ (1 / (48 * n : ℝ)) ∧ M ^ (1 / (48 * n : ℝ)) ≤ (M ^ (1 / (48 * n : ℝ))) ^ n ∧
      M = ((M ^ (1 / (48 * n : ℝ))) ^ n) ^ 48 ∧
      ∀ j : ℕ, (M ^ j) ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ j := by
  have w646646 : 0 ≤ M := by linarith
  have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 1 ≤ M ^ (1 / (48 * n : ℝ)) := Real.one_le_rpow hM (by positivity)
  refine ⟨hr, ?_, ?_, fun j => ?_⟩
  · calc M ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  · rw [← pow_mul, ← Real.rpow_natCast (M ^ _) (n * 48), ← Real.rpow_mul w646646]
    have h : (1 / (48 * n : ℝ)) * ((n * 48 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul w646646, ← Real.rpow_mul w646646,
      mul_comm]

theorem w020450 (a κ B : ℝ) (z : ℤ × ℤ) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / 4) (hB : 1 ≤ B)
    (h1 : B ≤ (z.2 : ℝ)) (h2 : (z.2 : ℝ) ≤ 2 * B) (h3 : |(z.1 : ℝ) - a * z.2| ≤ κ * z.2) :
    v115716 z ≤ (2 * |a| + 4) * B := by
  have w573381 : 0 ≤ (z.2 : ℝ) := by linarith
  have hu : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by
    calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
      _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
      _ = |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by rw [abs_mul, abs_of_nonneg w573381]
  have ha : 0 ≤ |a| := abs_nonneg a
  unfold v115716
  rw [abs_of_nonneg w573381]
  nlinarith

theorem w403078 (g h : w260135) (z : ℤ × ℤ) : val (g * h) z = val g z * val h z := by
  simp [val, ev]

theorem w262875 (a κ c : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ w447486 1 a κ c ↔
      |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < (z.2 : ℝ) := by
  simp [w447486]

end w400656

open w400656 in
theorem w317822 : w880270 := by
  intro w696288 w895632 w151888 w277716 w460165 f k a b ha w795580 hk w951016
  obtain ⟨F, a', b', w437290, hF, hsupp, htop, -⟩ := id w951016
  set n : ℕ := (4 * k + 2) * k with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  set ε : ℝ := 1 / (48 * n : ℝ) with w657258
  have hε : 0 < ε := by positivity
  obtain ⟨H₁, C₁, hH₁, hC₁, hchain⟩ := w696288 f ε hε
  obtain ⟨H₂, w440614, hH₂, w568087, c₀, w546330, hc₀, hsize⟩ := w277716 f k a b ε hk hε w951016
  have hd : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr w437290)
  set κ : ℝ := min w568087 (min (1 / 4) (|a' - a| / 4)) with w615772
  have hκ : 0 < κ := lt_min w546330 (lt_min (by norm_num) (by positivity))
  have w432186 : κ ≤ w568087 := min_le_left _ _
  have hκ₁ : κ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have w958848 : κ ≤ |a' - a| / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := max c₀ 1 with w215133
  set w779472 : ℝ := max w440614 1 with w356961
  have w362856 : 1 ≤ w779472 := le_max_right _ _
  set A₀ : ℝ := (|a'| + 1) / |a' - a| * C₁ with hA₀
  have w890871 : 0 ≤ A₀ := by positivity
  set c₂ : ℝ := 2 * |a| + 4 with hc₂
  have w560667 : 0 < c₂ := by positivity
  set D₀ : ℝ := (c₂ * w779472) ^ ε with w341762
  have w272412 : 0 ≤ D₀ := by positivity
  set Γ : ℝ := (A₀ * c₂ * D₀) ^ (k - 2) with hΓ
  obtain ⟨w189078, w725415⟩ := v655071 F k a b a' b' κ w779472 Γ hk ha w795580 w437290 hκ hκ₁ w958848 hsupp htop w460165 w151888
  have hsub : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ w447486 1 a κ c →
      ((z.1 : ℚ), (z.2 : ℚ)) ∈ w447486 1 a w568087 c₀ := by
    intro z hz
    rw [w262875] at hz ⊢
    have w573381 : 0 ≤ (z.2 : ℝ) := by linarith [le_max_right c₀ 1, hz.2]
    exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right w432186 w573381),
      lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  refine ⟨κ, c, hκ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  refine w895632 f (H₁ * H₂) (w447486 1 a κ c) (1 / 8) (max w779472 (2 * max w189078 0)) ((4 * k + 2 : ℕ) : ℝ)
    (mul_ne_zero hH₁ hH₂) (by norm_num) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hz
    have h : c < (q : ℝ) := hz.2
    have h1 : (1 : ℝ) ≤ q := by linarith [le_max_right c₀ 1]
    exact_mod_cast h1
  · intro z hz hH
    rw [w403078] at hH
    have h := (hsize z (hsub z hz) (right_ne_zero_of_mul hH)).1
    rw [Real.rpow_natCast]
    have h0 : 0 ≤ (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := by positivity
    calc (z.2 : ℝ) ≤ w440614 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := h
      _ ≤ max w779472 (2 * max w189078 0) * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  · intro N B hN hB T hT
    have hM : 1 ≤ 2 * N := by linarith
    obtain ⟨hr, w932241, w967500, w462571⟩ := w178685 (2 * N) n hM hn1
    set r : ℝ := (2 * N) ^ (1 / (48 * n : ℝ)) with w125413
    set y : ℝ := r ^ n with w964859
    have hy : 1 ≤ y := le_trans hr w932241
    have hy0 : 0 ≤ y := by linarith
    have w595136 : 0 ≤ N := by linarith
    have w251034 := w725415 y B T hy hB ?_
    · have w810681 : y ^ 42 ≤ 2 * N ^ (7 / 8 : ℝ) := by
        have e1 : y ^ 42 = (2 * N) ^ (7 / 8 : ℝ) := by
          rw [w967500, ← Real.rpow_natCast y 48, ← Real.rpow_mul hy0, ← Real.rpow_natCast y 42]
          norm_num
        have e2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [e1, Real.mul_rpow (by norm_num) w595136]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
      have w190810 : w189078 * y ^ 42 ≤ max w189078 0 * y ^ 42 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have w119880 : 0 ≤ N ^ (7 / 8 : ℝ) := by positivity
      rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
      have hm : 0 ≤ max w189078 0 := le_max_right _ _
      nlinarith [le_max_right w779472 (2 * max w189078 0), mul_le_mul_of_nonneg_left w810681 hm]
    · intro z hz
      obtain ⟨w055033, hH, hfN, h1, h2⟩ := hT z hz
      rw [w403078] at hH
      have w119855 := left_ne_zero_of_mul hH
      have w775326 := right_ne_zero_of_mul hH
      have ht := (w262875 a κ c z).1 w055033
      obtain ⟨w401429, hss⟩ := hsize z (hsub z w055033) w775326
      have w741467 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
      have hf1 : 1 + |(val f z : ℝ)| ≤ 2 * N := by linarith
      refine ⟨h1, h2, ht.1, ?_, ?_⟩
      · calc |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ w440614 * (1 + |(val f z : ℝ)|) ^ (1 + ε) := hss
          _ ≤ w779472 * (2 * N) ^ (1 + ε) :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hf1 (by positivity))
              (by positivity) (by positivity)
          _ = w779472 * (2 * N * r) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ w779472 * y ^ 49 := by
            rw [pow_succ, ← w967500]
            gcongr
      · have w197245 := w321448 f F a b a' b' w437290 hF C₁ ε (by linarith) z (hchain z w119855) (k - 2)
        have w240261 := w020450 a κ B z hκ.le hκ₁ hB h1 h2 ht.1
        have w809678 : 0 < v115716 z := by unfold v115716; positivity
        have hBC : B ≤ w779472 * (2 * N) ^ (4 * k + 2) :=
          calc B ≤ (z.2 : ℝ) := h1
            _ ≤ w440614 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := w401429
            _ ≤ w779472 * (2 * N) ^ (4 * k + 2) :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hf1 _)
                (by positivity) (by positivity)
        have w500740 : c₂ * B ≤ c₂ * w779472 * (2 * N) ^ (4 * k + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBC w560667.le
        have w038606 : v115716 z ^ ε ≤ D₀ * r ^ (4 * k + 2) := by
          calc v115716 z ^ ε ≤ (c₂ * w779472 * (2 * N) ^ (4 * k + 2)) ^ ε :=
                Real.rpow_le_rpow w809678.le (w240261.trans w500740) hε.le
            _ = D₀ * r ^ (4 * k + 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), w462571]
        have w450802 : v115716 z ^ (1 + ε) ≤ c₂ * B * (D₀ * r ^ (4 * k + 2)) := by
          rw [Real.rpow_add w809678, Real.rpow_one]
          exact mul_le_mul w240261 w038606 (by positivity) (by positivity)
        have w999132 : (4 * k + 2) * (k - 2) ≤ n := by
          rw [hn]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hrk : r ^ ((4 * k + 2) * (k - 2)) ≤ y := pow_le_pow_right₀ hr w999132
        have w684133 : 0 ≤ v115716 z ^ (1 + ε) := by positivity
        calc |MvPolynomial.eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b']
              ((MvPolynomial.pderiv 0)^[k - 2] F)|
            ≤ (A₀ * v115716 z ^ (1 + ε)) ^ (k - 2) * |(val f z : ℝ)| := w197245
          _ ≤ (A₀ * (c₂ * B * (D₀ * r ^ (4 * k + 2)))) ^ (k - 2) * (2 * N) := by
            gcongr
            linarith
          _ = (A₀ * c₂ * D₀ * B * r ^ (4 * k + 2)) ^ (k - 2) * (2 * N) := by ring
          _ = Γ * B ^ (k - 2) * r ^ ((4 * k + 2) * (k - 2)) * (2 * N) := by
            rw [hΓ, pow_mul, mul_pow, mul_pow]
          _ ≤ Γ * B ^ (k - 2) * y * y ^ 48 := by
            rw [← w967500]
            gcongr
          _ = Γ * B ^ (k - 2) * y ^ 49 := by ring

end w439130.v648205.w626428
