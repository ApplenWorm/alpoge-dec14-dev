module
public import P.M91130
public import P.M69944
public import P.M48164
public import P.M82399
public import P.M07945
public import P.M14048
public import P.M60266
public import P.M03510

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w187325

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216 w920300.v599355 w920300.w047857

theorem w325311 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, w883580.w081091 sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.w514595 sc q (a φ),
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : v617641, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) ((R : ℝ) / (w964453 h : ℝ)) (w648824.v670591 sc 5) := by
  obtain ⟨w201609, hCf⟩ := w920300.Filter.w324553.w262271
  refine ⟨0, fun ce _ w779472 => ⟨w201609 + w779472 + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS e q _ _ _ _ _ a _ _ 𝓔 w800729 _ v w573381
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hS.w370779.w712866
  have w423507 : (0 : ℝ) < Θ := by linarith [hS.w076532]
  have w506095 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.w076532])
  have w154330 : Real.log sc.T ≤ Θ := by
    have := hS.w198321
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg w420040]
  have w052934 : (w779472 : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show w779472 ≤ C by omega)) hS.w589959
  have w155282 : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt w423507.le
    have w659897 : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.w076532])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have w691835 : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 w423507)
      rw [Real.log_sqrt w423507.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left w691835 w423507.le
    have a2 := mul_le_mul_of_nonneg_left w659897 (mul_nonneg w423507.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have w560602 : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right w423507.le (by linarith)
    linarith
  have w480247 : Real.log ((N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (w779472 : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have w656579 : (0 : ℝ) < w779472 := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have w367301 : Real.log w779472 ≤ Real.log Θ := Real.log_le_log w656579 w052934
      have w428159 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.w592938 hS.w937904 (Nat.cast_nonneg _) w423507.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul w423507.ne' w423507.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left w367301 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.w937904 w506095
      have w823203 := mul_le_mul_of_nonneg_left w428159 (Nat.cast_nonneg w779472 : (0 : ℝ) ≤ w779472)
      have w748634 := mul_le_mul_of_nonneg_right w052934 (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.w880545]
  have w116903 : 0 < w648824.v670591 sc 5 := by
    unfold w648824.v670591
    exact Real.rpow_pos_of_pos w404670 _
  have w122121 : w648824.v670591 sc 5 ≤ 1 := by
    unfold w648824.v670591
    exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hlo : Real.log (w648824.v670591 sc 5)⁻¹ ≤ Θ := by
    unfold w648824.v670591
    rw [Real.log_inv, Real.log_rpow w404670]
    linarith [Real.log_nonneg w857782]
  have hϖ : (w964453 h : ℝ) = 2 / 5 * h := by
    unfold w964453
    exact Real.coe_toNNReal _ (by linarith)
  have w845218 : (0 : ℝ) < w964453 h := by rw [hϖ]; linarith
  have hR : Θ ^ w201609 * (1 + Real.log (w648824.v670591 sc 5)⁻¹) ≤ (R : ℝ) / (w964453 h : ℝ) := by
    calc Θ ^ w201609 * (1 + Real.log (w648824.v670591 sc 5)⁻¹) ≤ Θ ^ w201609 * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.w076532]) (pow_nonneg w423507.le _)
      _ = Θ ^ (w201609 + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.w076532]) (by omega)
      _ ≤ (R : ℝ) / (w964453 h : ℝ) := by
          rw [le_div_iff₀ w845218]
          linarith [hS.w492416]
  exact hCf w 𝓔 Θ _ hS.w076532 hS.w592938 hS.w937904 w800729.2.2 w480247 (w648824.v670591 sc 5) w116903 w122121 _ hR v w573381

end w920300.Base.w187325
