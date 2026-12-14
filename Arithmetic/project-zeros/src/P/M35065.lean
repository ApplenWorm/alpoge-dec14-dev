module
public import P.M91130
public import P.M01033
public import P.M48589
public import P.M05530
public import P.M66799
public import P.M86618
public import P.M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v599355

open Classical

theorem w454235 (hH : w883580.w416668) (hT : v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ w328809 : ℝ, 0 < w328809 ∧ ∀ w915899 : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ U : ℝ) (n κ kl w202795 w625294 R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → w437033 ce C₁ c B x sc h η ε Θ n κ kl w202795 w625294 R → ε = (n : ℝ) ^ (-w328809) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ w964453 h * Θ ^ (C₁ + 1) → Real.log w625294 ≤ w915899 * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ w625294 →
      (w625294 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (w737879 w sc h η β n (Fin κ × Fin N) q q₁
        (w102161 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (w122754 κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (w122754 κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (w122754 κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨w269188, hO⟩ := w652680.w143285 hH hT
  refine ⟨w269188, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun w915899 => ?_⟩
  obtain ⟨C', hC', hM⟩ := w652680.w065388 C₀ C w915899 hC₀ hC
  refine ⟨C', hC', fun ϑ A w370961 => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A w370961 K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl w202795 w625294 R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη w719298 hR
    w271105 hq₁ hq w879549 w556780 hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have w501123 : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hε0 : 0 < ε := hS.ε_pos
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hS.w370779.w712866
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have hS₁ : w437033 ce C₁ c₁ B x sc h η ε Θ n κ kl w202795 w625294 R := hS.mono hx0 le_rfl (le_max_left _ _)
  have w209012 : w437033 ce C₁ c₀ B x sc h η ε Θ n κ kl w202795 w625294 R := hS.mono hx0 le_rfl (le_max_right _ _)
  have w018422 : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) w501123
  have w434895 : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (le_max_left _ _)) (by positivity)) hq₁
  have w419573 : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ w625294 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (le_max_left _ _)) (by positivity)) w556780
  have hY' : (w625294 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w306346 (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl w202795 w625294 R W q q₁ hS₁ hx0 hβ hβ' w018422 hR w434895 hq w879549 w419573 hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ w625294 N q q₁ hx₁ w209012.w370779 hε hS.w219194 hn₁ hn₂ hn₃ hn₄ w719298 w209012.w817031 w271105 hU₁ hU₂
    hN₁ hK₁ hK₂ I

end w920300.Base
