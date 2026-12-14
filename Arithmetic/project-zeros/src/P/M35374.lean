module

public import P.M71440
public import P.M55327
public import P.M04769
public import P.M18009
public import P.M94480
public import P.M59365
public import P.M89178

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w431443

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v193216.w467935

variable {w : w883580.w178017}

theorem w602752 {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : w889322 w Γ) :
    w889322.smul a (w889322.smul b y) = w889322.smul (a * b) y := by
  apply w547256
  funext X
  simp only [w889322.smul, smul_smul]

theorem w580819 {Γ : Type} [Fintype Γ] (y : w889322 w Γ) : w889322.smul 1 y = y := by
  apply w547256
  funext X
  simp only [w889322.smul, one_smul]

theorem w033569 {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : w889322 w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : w623087 y y' e) :
    w623087 (w255945 r y) (w255945 r y') (r * Real.sqrt (r + 1) * e) := by
  unfold w255945
  refine w649958 (w623087.v663963 _ (w623087.v361912 fun l : Fin (r + 1) => w623087.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem w972311 {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → w189047}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : v568754 w sc h η P (fun _ => q) D R o ε)
    (hT : w648824.w841544 sc) (w679150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (w755196 : ∀ a, w.w514595 sc Q ((P a).w321324 h η))
    (J : ∀ a, w.w514595 sc q ((P a).w321324 h η)) :
    w623087 st.y (w889322.v361912 fun a => (J a).tow223076.tow889322)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, w623087 (st.ζ a).tow889322 (J a).tow223076.tow889322 (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := w648824.w985539 hT w679150 (J a)
    have h1 := w648824.w831460 hQ w869645 (w755196 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine w503970 st.w305471 (w649958 (w623087.v361912 hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.w487912))]
  ring


theorem w049824 {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < w355499 η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have w911673 : Real.log 1.8 / η ≤ (w355499 η : ℝ) := by
      unfold w355499
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (w355499 η : ℝ) := lt_of_lt_of_le h5 w911673
    have w376869 : k + 1 < w355499 η := by exact_mod_cast h7
    omega

theorem w726423 {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (w189047.w225257 g).v364617 m 0 (w355499 η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w189047.w225257]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [w189047.w225257]
    split_ifs <;> simp
  · simp only [w189047.w225257]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [w189047.w225257] at w713276
    split_ifs at w713276 with h1
    · exact w049824 hη (hg k (by omega))
    · exact absurd rfl w713276

theorem w717778 {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (w476590 r g l).v364617 m 0 (w355499 η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w476590]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [w476590]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [w476590]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [w476590] at w713276
    split_ifs at w713276 with h1
    · exact w049824 hη (hg k (by omega))
    · exact absurd rfl w713276

theorem w575994 {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (w538917 : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (w737205 : 1 / T ≤ τ) (w327658 : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (w424446 : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have w551961 : 0 ≤ τ := le_trans (by positivity) w737205
  have w420040 : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have w004599 : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have w944431 : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [w420040, w004599, w944431, inv_mul_le_iff₀ (by positivity)]
  have w819175 : 0 ≤ C := by linarith
  have w055818 : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have w984677 : C ≤ r * C := le_mul_of_one_le_left w819175 hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr w737205) h1]
  have w501123 : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have w961853 : 0 ≤ v := by linarith
  have w238005 : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg w551961 (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg w424446 w055818)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 w961853]
  nlinarith [hx1, hx2, hx3, w501123, w238005]

end w920300.v599355.w431443
