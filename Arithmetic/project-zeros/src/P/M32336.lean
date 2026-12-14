module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M07908
public import P.M71805

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w444494

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w717778 {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (w531083 : w211475 η m g) (a : σ₀) (l : ℕ) :
    (w476590 r (g a) l).v364617 m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [w476590]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [w476590]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := w531083.1 a k; omega
    simp [w476590, this]
  · intro j k w713276
    have hj : j < g a k := by
      by_contra hj
      exact w713276 (by simp [w476590, hj])
    obtain ⟨h1, h2⟩ := w531083.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have w911673 : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem w454664 (hH : w416668) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → w648824.w841544 sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.w514595 sc Q₀ ((w476590 r (g α.1) α.2).w321324 h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := w502244.w763012.w244194 hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g w978939 w878374 h1r hrm hmn w531083 w458178 w387727 _ Q₀ _ w686030 w938919
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w978939.w712866
  have w767044 : 0 < h := by linarith
  have w306346 : 1 ≤ h * sc.T := by nlinarith
  have w103363 : η ≤ 1 / 50 := by linarith
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [w878374.ge]) (by omega)) w878374.pow_le
  have w678708 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 hcF
  have w722820 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; norm_num)
    have h1 := (sc.w694196 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ w306346) w978939.w406919
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set w779923 := w502244.w763012.w827927 w767044 w458178 w103363 0 k₁ with hgr
  have hβ : w779923.β = h := by simp [w779923, w502244.w763012.w827927]
  have w463900 : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) w458178.le
  have w057517 : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (w779923.K : ℝ) = k₁ := by
    simp only [w779923, w502244.w763012.w827927, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg w057517
  have w878131 : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have w486733 : w779923.η = η := by simp [w779923, w502244.w763012.w827927]
  have w643445 : w386538 cF sc w779923 sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, w978939.w537392, ?_, w978939.w272391⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right w463900 (inv_nonneg.2 w458178.le)
      have h2 := w878374.eta
      have h3 := w878374.ge
      nlinarith
    · rw [hK, w486733]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right w878131 w458178
        rw [add_mul, div_mul_cancel₀ _ w458178.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ w857782 hcF) w978939.w712866
    · rw [hβ]; exact le_trans w678708 w978939.w406919
    · rw [hβ]; exact le_trans w678708 w978939.w659948
    · intro P hP
      obtain ⟨h1, h2⟩ := w978939.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ w857782 hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (w779923.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans w678708 w978939.w919198
  have hτ : w779923.β⁻¹ ≤ sc.τ := by rw [hβ]; exact w978939.w669941
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have w538395 : sc.Y ^ sc.n * (w779923.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ w722820 (by omega)) w678708 (by positivity)
      (by positivity)) w686030
  have w154330 : Real.log Q₀ ≤ sc.T := by
    refine le_trans w938919 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, w408410, -⟩ := w502244.w763012.w489515 (w476590 r (g α.1) α.2)
    (w717778 w458178 h1r w531083 α.1 α.2) w767044 w458178 w103363
  have w545690 : w849085 sc.n ((w476590 r (g α.1) α.2).w321324 h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc w779923 w643445 hG w978939.w314360 hτ _ Q₀ w545690 w408410 hle w538395 w154330

end w920300.v599355.w444494
