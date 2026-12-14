module

public import P.M91130

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w153456.w259742

open w883580

theorem w328903 {ce C c : ℕ} {B x : ℝ} {sc : w816080} {h η ε Θ : ℝ} {m κ kl w202795 N R : ℕ}
    (hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (w964453 h : ℝ) ∧ (w964453 h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (w201609 cf : ℕ) (β : ℝ), w201609 ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (w201609 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.w370779
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w879478
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) w879478
  have hh : 0 < h := hS.hh
  have w944431 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ w857782 (by omega : 2 ≤ c)).trans hs.w712866
  have w112154 : sc.T ≤ h := by nlinarith
  have w646872 : h ≤ h * sc.T := by nlinarith
  have w983141 : 100 * h ≤ h * sc.T := by nlinarith
  have w306346 : 1 ≤ h * sc.T := by nlinarith
  have w593036 : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ w306346 hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.w654244
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have w108215 : sc.lo ≤ sc.Y := le_trans (sc.w694196 P hP).1 (sc.w694196 P hP).2
  have w797787 : (h * sc.T) ^ c ≤ sc.Y := hs.w406919.trans w108215
  have hY : h * sc.T ≤ sc.Y := w593036.trans w797787
  have w722820 : 1 ≤ sc.Y := by linarith
  have w597482 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.w098468
  have w515559 : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ w722820 hn1
  have w671926 : 0 ≤ sc.Y ^ sc.n := pow_nonneg w597482.le _
  have hG : h * sc.T ≤ sc.G := w593036.trans hs.w919198
  have w739744 : h ≤ sc.G := w646872.trans hG
  have w005050 : (100 : ℝ) ≤ sc.G := w879478.trans sc.w935568
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : 1 ≤ Θ := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w731313 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ w650868 hc).trans hS.w817031
  have w671688 : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ w650868 hc1 : Θ ≤ Θ ^ c).trans hS.w817031
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg w423507 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg w423507 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le w731313
  have w134156 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ w423507
    nlinarith
  have w625366 : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos w597482 (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (w964453 h : ℝ) = 2 / 5 * h := by
    unfold w964453
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.w219194]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.w937904
    nlinarith
  · have hm := hS.w937904
    have hk := hS.w592938
    have w532320 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) w423507
    linarith
  · have hτ : 0 < sc.τ := sc.w282656
    have w673009 : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.w849148 hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ w722820 (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left w673009 w671926
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le w671926)
    have w042049 : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left w625366 hτ.le
    rw [hsplit] at w042049
    nlinarith [p1, p2, w042049]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have w087246 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right w739744 (sq_nonneg sc.G)
      have w694113 : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [w694113]
      exact this
    have w105579 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have w926136 : (κ : ℝ) ≤ sc.G := hS.w592938.trans (w671688.trans sc.w935568)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul w926136 (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro w201609 cf β hCf hcf hβ w909999
    have w523108 : (w201609 : ℝ) ≤ sc.Y := by
      have : (w201609 : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.w589959]
    have w821773 : (w201609 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) w523108 m).trans (pow_le_pow_right₀ w722820 hS.w206267)
    have w300150 : 0 ≤ β * sc.T := mul_nonneg hβ.le w404670.le
    have w813904 : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right w909999 w404670.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ w300150 hb).trans (one_le_pow₀ w306346)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ w300150 w813904 c)
    have w924906 : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (w797787.trans w515559)
    calc (w201609 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right w821773 w671926) w924906 (pow_nonneg w300150 _) (mul_nonneg w671926 w671926)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := w625366

end w920300.Base.w153456.w259742
