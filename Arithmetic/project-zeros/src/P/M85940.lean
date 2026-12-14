module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013
public import P.M32319
public import P.M23901
public import P.M09968


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997.w699070

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w980157 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ),
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), ∀ α, w464626 (ζ α) := by
  obtain ⟨w591178, hC⟩ := w920300.v476208.w991620 hH
  refine ⟨w591178, fun ce hce => ⟨max w591178 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R hS W _ hW w556780
  have w772902 : w591178 ≤ c := le_trans (le_max_left _ _) hc
  have w009678 : 2 ≤ c := le_trans (le_max_right _ _) hc
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w245485 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 w009678).trans hS.w817031
  have w671688 : Θ ≤ sc.T / 4 := by nlinarith
  have w216720 : (4 : ℝ) ≤ sc.T := by nlinarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, w874779, -⟩ := hS.wide
  have w195375 : (1 : ℝ) ≤ (w539914 h η hS.hh hS.hη hS.w018422 kl w202795).β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) ≤ (w539914 h η hS.hh hS.hη hS.w018422 kl w202795).β * sc.T :=
    one_le_mul_of_one_le_of_one_le w195375 w857782
  have he : sc.e ≤ (sc.T ^ w591178)⁻¹ := by
    rw [hS.w370779.w314360]
    exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hce)
  have hG : ((w539914 h η hS.hh hS.hη hS.w018422 kl w202795).β * sc.T) ^ w591178 ≤ sc.G :=
    (pow_le_pow_right₀ w813904 w772902).trans hS.w720465
  have w216978 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.w421817]
  have w143865 : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 w216978).ne'
  obtain ⟨q₀, hq₀, w022436, w360158⟩ := Nat.exists_prime_lt_and_le_two_mul _ w143865
  have w007762 : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast w022436
    linarith
  have w856385 : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast w360158
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have w376869 : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.w973488 (by norm_num)
  have w517208 : Θ ≤ sc.T / 100 := by nlinarith
  have w474728 : (q₀ : ℝ) ≤ sc.T := by linarith
  have w306891 : (q₀ : ℝ) ≤ 16 / ε :=
    w856385.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have w354342 : Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := w492903.w683519 hS.hη hS.w018422 hε0 hS.w421817 hS.w510850 hS.w875444
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) w216720
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul w007762 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ w591178 ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) w306891 m
    have h2 : sc.T ^ w591178 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 w772902
    calc (q₀ : ℝ) ^ m * sc.T ^ w591178 ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos w404670 _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have w993194 : Real.log W ≤ sc.T / 4 := by
    have w537358 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast w556780)
    linarith [hS.w880545]
  have key : ∀ α : w536022 κ m, ∃ ζ : w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), w464626 ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      w492903.w658109 hS.hh hS.hη hS.w018422 hε0 hS.w421817 hS.m_pos hS.w510850 hS.w875444 (α.2 : ℕ)
    refine hC w sc (w539914 h η hS.hh hS.hη hS.w018422 kl w202795) ⟨⟨he, hS.w437426⟩, w883580.w481519.w451129 hS.wide w772902⟩ hG
      q₀ hq₀ w474728 0 (kl + w202795) (zero_add _).le w354342 _ m hS.w206267 hst hle hon ?_ W hqW w993194
    intro j μ w713276
    by_contra hno
    apply w713276
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end w920300.Base.v476997.w699070
