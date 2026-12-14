module

public import P.M29208

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology NumberField


theorem w762032 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * rexp (-a * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id, pow_one, neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem w522067 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => rexp (-a * t)) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
    fun t => ?_
  simp only [Function.comp_apply, id, neg_mul]

theorem w020698 {𝒬 : Set ℕ} (h : w812585 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ Real.log ((q' : ℝ) / q) ∧ Real.log ((q' : ℝ) / q) ≤ η := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  have w740289 : ∀ᶠ t : ℝ in atTop,
      (|B| / η * t + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c := by
    have hlim := (((w762032 hσ).const_mul 2).add
      (w762032 hA)).const_mul (|B| / η) |>.add
      (((w522067 hσ).const_mul 2).add (w522067 hA))
    simp only [mul_zero, add_zero] at hlim
    exact (hlim.congr fun t => by ring).eventually (gt_mem_nhds hc)
  filter_upwards [tendsto_exp_atTop.eventually hab, w740289, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt w846707
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  by_contra hno
  push Not at hno
  set ρ := rexp (-σ * t) with hρ
  have w401770 : 0 < ρ := Real.exp_pos _
  have w653026 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set kf : ℕ → ℕ := fun q => ⌊Real.log q / η⌋₊ with hkf
  have hmem : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨?_, ?_, hq.2⟩
    · rw [mul_comm]
      exact Nat.ceil_le.mp hq.1.1
    · rw [mul_comm]
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2
  have hmaps : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      kf q ∈ Finset.range (⌊|B| * t / η⌋₊ + 1) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hmem q hq
    have w190203 : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have w463900 : Real.log q ≤ B * t := by
      rw [← Real.log_exp (B * t)]
      exact Real.log_le_log w190203 h2
    have hBt : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) w846707
    exact div_le_div_of_nonneg_right (w463900.trans hBt) hη.le
  have w423081 : ∀ k : ℕ,
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    intro k
    set G := ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
      (fun q => kf q = k) with hG
    rcases G.eq_empty_or_nonempty with w736210 | w713276
    · rw [w736210, Finset.sum_empty]
      positivity
    set m := G.min' w713276 with hm
    have w763151 : m ∈ G := Finset.min'_mem G w713276
    have w118301 := (Finset.mem_filter.mp w763151).1
    obtain ⟨hm1, -, w710219⟩ := hmem m w118301
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm1
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q w074307
      have w674725 := (Finset.mem_filter.mp w074307).1
      have w912812 := (Finset.mem_filter.mp w074307).2
      have w062960 := (Finset.mem_filter.mp w763151).2
      obtain ⟨w094685, w423175, w071167⟩ := hmem q w674725
      have w125084 : m ≤ q := Finset.min'_le G q w074307
      refine ⟨w125084, ?_⟩
      by_contra hgt
      push Not at hgt
      have w190203 : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) w094685
      have hlt' : (m : ℝ) * rexp ρ < q := (Nat.floor_lt (by positivity)).mp hgt
      have w496657 : 0 ≤ Real.log m := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have w142431 : 0 ≤ Real.log q := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have w737802 : ρ < Real.log ((q : ℝ) / m) := by
        rw [Real.lt_log_iff_exp_lt (div_pos w190203 hm0), lt_div_iff₀ hm0, mul_comm]
        exact hlt'
      have w018422 : Real.log ((q : ℝ) / m) < η := by
        rw [Real.log_div w190203.ne' hm0.ne']
        have e1 := (Nat.floor_eq_iff (div_nonneg w142431 hη.le)).mp w912812
        have e2 := (Nat.floor_eq_iff (div_nonneg w496657 hη.le)).mp w062960
        have : Real.log q / η - Real.log m / η < 1 := by linarith [e1.2, e2.1]
        rw [← sub_div, div_lt_one hη] at this
        exact this
      have := hno m w710219 q w071167 hm1 (by linarith [(hmem m w118301).2.1]) w094685 w423175 w737802.le
      linarith
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact one_div_le_one_div_of_le hm0 (by exact_mod_cast (hle q hq).1)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq =>
            Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have w855598 : m ≤ ⌊(m : ℝ) * rexp ρ⌋₊ + 1 := by
            have := (hle m w763151).2
            omega
          rw [Nat.card_Icc, Nat.cast_sub w855598, Nat.cast_add, Nat.cast_one]
          have := Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)
          linarith
      _ = (rexp ρ - 1) + 1 / m := by field_simp; ring
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have h1 : rexp ρ - 1 ≤ 2 * ρ := by
            have := Real.abs_exp_sub_one_le (x := ρ) (by rw [abs_of_pos w401770]; exact w653026)
            rw [abs_of_pos w401770] at this
            exact (le_abs_self _).trans this
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hm1
          linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have w446516 : ∑ k ∈ Finset.range (⌊|B| * t / η⌋₊ + 1),
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤
      (|B| / η * t + 1) * (2 * ρ + rexp (-A * t)) := by
    refine (Finset.sum_le_sum fun k _ => w423081 k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / η)
    push_cast
    have e : |B| * t / η = |B| / η * t := by ring
    linarith
  linarith

theorem w812585.v707234 {𝒬 : Set ℕ} (h : w812585 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hab] with t hsum
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  have w713276 : ∑ q ∈ Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊ with q ∈ 𝒬, (1 : ℝ) / q ≠ 0 :=
    (lt_of_lt_of_le hc hsum).ne'
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  refine ⟨q, hq.2, ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.ceil_le.mp hq.1.1
  · rw [mul_comm]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2

end w883580
