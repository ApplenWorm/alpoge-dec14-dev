module

public import P.M52628
public import P.M06661
public import P.M48366

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466

theorem w989261 {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have w423507 : 0 < Θ := by linarith
  have w441559 : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log w423507]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem w033939 {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem w465816 : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : w816080) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (w018422 : η ≤ 1 / 50) (i₀ w202795 : ℕ), w665743.w864537 ce c' B x sc h → c₀ ≤ ce → w648824.w841544 sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → w202795 = ⌈Real.log 2 / η⌉₊ →
    w111917 c₀ sc (Base.w539914 h η hh hη w018422 i₀ w202795) ∧ w386538 c sc (Base.w539914 h η hh hη w018422 i₀ w202795) sc.T ∧
      ((Base.w539914 h η hh hη w018422 i₀ w202795).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη w018422 i₀ w202795 hS hce _ hΘ w671688 w289208 hi₀ w407437
  obtain ⟨g, hg⟩ : ∃ g, g = Base.w539914 h η hh hη w018422 i₀ w202795 := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have w333139 : g.K = i₀ + w202795 := by rw [hg]; rfl
  have w486733 : g.η = η := by rw [hg]; rfl
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w048194 : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ w650868 hn).trans w671688
  have w463900 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
  have w701380 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos w423507).trans (by linarith)
  have w198273 : 0 < η⁻¹ := inv_pos.mpr hη
  have w667311 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (w989261 hΘ (by linarith)).trans (w048194 (c + 1) (by omega))
  have w518487 : (w202795 : ℝ) < Real.log 2 / η + 1 := by
    rw [w407437]; exact Nat.ceil_lt_add_one (div_nonneg w746835 hη.le)
  have w908825 : (w202795 : ℝ) * η ≤ 1 := by
    have h1 : (w202795 : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right w518487 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have w696129 : (w202795 : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) w198273.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) w289208 w198273.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [w333139]
    push_cast
    have hc := w033939 (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + w202795 ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + w202795 ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := w048194 (c + 5) (by omega)
  have w491383 : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [w333139, w486733]
    push_cast
    refine (w989261 hΘ ?_).trans (w048194 (c + 1) (by omega))
    nlinarith
  have w646872 : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ w857782).trans hS.w712866
    nlinarith
  have w909999 : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have w813904 : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.w751549.le w404670.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ w646872 hd
  have w193087 : ∀ d, d + 1 ≤ c₀ + c + 6 → w386538 d sc g sc.T := by
    intro d hd
    unfold w386538
    refine ⟨hK, w491383, ?_, (w813904 d (by omega)).trans hS.w406919, (w813904 d (by omega)).trans hS.w659948,
      hS.w537392, ?_, hS.w272391⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ w857782 hd
        _ ≤ h := hS.w712866
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, w193087 c (by omega), (w813904 c (by omega)).trans hS.w919198⟩
  unfold w111917
  refine ⟨⟨?_, ?_⟩, w193087 c₀ (by omega)⟩
  · rw [hS.w314360]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.w849148

end w920300.v599355
