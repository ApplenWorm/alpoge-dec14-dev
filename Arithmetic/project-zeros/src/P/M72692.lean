module
public import P.M48164
public import P.M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w134787.w377994

open w883580 w920300.v359527

private theorem w544105 (g : w566519) {i k : ℕ} (hik : i ≠ k) : Disjoint (g.w158275 i) (g.w158275 k) := by
  wlog h : i < k generalizing i k
  · exact (this hik.symm (lt_of_le_of_ne (not_lt.mp h) hik.symm)).symm
  rw [Set.disjoint_left]
  intro μ hi hk
  simp only [w566519.w158275, Set.mem_Ioc] at hi hk
  have hle : ((i : ℝ) + 1) * g.η ≤ (k : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.w890138.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.w751549.le
  linarith [hi.2, hk.1]

private theorem w423260 (g : w566519) (i : ℕ) : MeasurableSet (g.w158275 i) := by
  unfold w566519.w158275; exact measurableSet_Ioc

private theorem w519752 (g : w566519) (f : ℕ → ℕ) (r l j : ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.w158275 i₀) :
    w200977 g f r l j μ = if j < f i₀ then
      (((5 * r + (r - (l + j)) - (l + j + 1 - f i₀) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) else 0 := by
  unfold w200977
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [Set.indicator_of_mem hμ]
  · intro i _ w713276
    have : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (w544105 g w713276) h hμ
    split_ifs <;> simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

private theorem w756059 (g : w566519) (f : ℕ → ℕ) (r l j : ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.w158275 i) :
    w200977 g f r l j μ = 0 := by
  unfold w200977
  refine Finset.sum_eq_zero fun i hi => ?_
  have := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [this]

private theorem w972353 (g : w566519) (U : Finset ℕ) (r l j : ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.w158275 i₀) :
    w176730 g U r l j μ = if i₀ ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0 := by
  unfold w176730
  by_cases hU : i₀ ∈ U
  · rw [if_pos hU, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ w713276
      have : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (w544105 g w713276) h hμ
      simp [this]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hU, hi₀⟩) h
  · rw [if_neg hU]
    refine Finset.sum_eq_zero fun i hi => ?_
    have w713276 : i ≠ i₀ := fun h => hU (h ▸ (Finset.mem_filter.mp hi).1)
    have : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (w544105 g w713276) h hμ
    simp [this]

private theorem w206539 (g : w566519) (U : Finset ℕ) (r l j : ℕ) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.w158275 i) : w176730 g U r l j μ = 0 := by
  unfold w176730
  refine Finset.sum_eq_zero fun i hi => ?_
  have := h i (Finset.mem_filter.mp hi).2
  simp [this]

private theorem w419891 (g : w566519) (f : ℕ → ℕ) (r l j : ℕ) (μ : ℝ) : w200977 g f r l j μ ≤ 1 := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := hμ
    rw [w519752 g f r l j hi₀ hμ]
    split_ifs
    · refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (by omega : 5 * r + (r - (l + j)) - (l + j + 1 - f i₀) ≤ 10 * r)
    · positivity
  · push_neg at hμ
    rw [w756059 g f r l j hμ]; positivity

private theorem w193033 (g : w566519) (f : ℕ → ℕ) (r l m : ℕ) (μ : ℝ) :
    w200977 g f r l (m + 1) μ ≤ w200977 g f r l m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := hμ
    rw [w519752 g f r l _ hi₀ hμ, w519752 g f r l _ hi₀ hμ]
    generalize f i₀ = F
    by_cases h1 : m + 1 < F
    · rw [if_pos h1, if_pos (by omega)]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : 5 * r + (r - (l + (m + 1))) - (l + (m + 1) + 1 - F) ≤
        5 * r + (r - (l + m)) - (l + m + 1 - F))
    · rw [if_neg h1]
      positivity
  · push_neg at hμ
    rw [w756059 g f r l _ hμ, w756059 g f r l _ hμ]

theorem w650086 {m N : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : w849085 m a) (hmN : m ≤ N) : w849085 N a :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hmN hk)⟩

theorem w008136 {N : ℕ} {a : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (h : w849085 N a) :
    w849085 N fun m μ => a m μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h
  refine ⟨fun m => (hm m).sub_const θ, ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun k hk => ?_⟩
  funext μ
  simp [congrFun (hz k hk) μ]

theorem w703934 {g : w566519} {a : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (h : g.w616240 a) :
    g.w616240 fun m μ => a m μ - θ := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [h.1 m i hi μ hμ μ' hμ']
  · simp [h.2 m μ hμ]

theorem w760038 (g : w566519) (U : Finset ℕ) (n' r l : ℕ) :
    w849085 n' (w200977 g (fun i => if i ∈ U then n' else 0) r l) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => w419891 g _ r l m μ⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have key : ∀ i, Measurable fun μ : ℝ => (if m < (if i ∈ U then n' else 0) then
        (((5 * r + (r - (l + m)) - (l + m + 1 - (if i ∈ U then n' else 0)) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) •
          (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ else 0) := by
      intro i
      by_cases hm : m < (if i ∈ U then n' else 0)
      · simp only [hm, ↓reduceIte]
        exact ((measurable_one : Measurable (1 : ℝ → ℝ≥0)).indicator (w423260 g i)).const_smul
          ((((5 * r + (r - (l + m)) - (l + m + 1 - (if i ∈ U then n' else 0)) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)))
      · simp only [hm, ↓reduceIte]
        exact measurable_const
    exact Finset.measurable_sum _ fun i _ => key i
  · exact w193033 g _ r l m μ
  · funext μ
    simp only [w200977, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    split_ifs <;> omega

theorem w202793 (g : w566519) (f : ℕ → ℕ) (r l : ℕ) : g.w616240 (w200977 g f r l) :=
  ⟨fun m i hi μ hμ μ' hμ' => by rw [w519752 g f r l m hi hμ, w519752 g f r l m hi hμ'],
    fun m μ h => w756059 g f r l m h⟩

theorem w701129 (g : w566519) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : ℕ) : ∀ j μ, w200977 g f r l j μ ≤ 1 :=
  fun j μ => w419891 g f r l j μ

theorem w998023 (g : w566519) (U : Finset ℕ) {n' r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n') (l : ℕ) :
    (fun j μ => w200977 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) =
      (1 / 10 : ℝ≥0) • w176730 g U r l := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := hμ
    rw [w519752 g _ r l j hi₀ hμ, w972353 g U r l j hi₀ hμ]
    by_cases hi : i₀ ∈ U
    · simp only [hi, if_true]
      by_cases hj : j < n'
      · rw [if_pos hj]
        by_cases hν : l + j + 1 ≤ n'
        · have h0 : l + j + 1 - n' = 0 := by omega
          rw [h0, Nat.sub_zero]
          generalize r - (l + j) = x
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have key : ((5 * r + x : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) = 1 / 2 + 1 / 10 * ((x : ℝ≥0) / (r : ℝ≥0)) := by
            apply NNReal.eq
            push_cast
            field_simp
            ring
          rw [key, add_tsub_cancel_left]
        · have hx : r - (l + j) = 0 := by omega
          have hN : 5 * r + (r - (l + j)) - (l + j + 1 - n') ≤ 5 * r := by omega
          rw [hx]
          simp only [Nat.cast_zero, zero_div, mul_zero]
          apply tsub_eq_zero_of_le
          rw [hx] at hN
          generalize 5 * r + 0 - (l + j + 1 - n') = N at hN ⊢
          rw [← NNReal.coe_le_coe]
          have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          have hN' : (N : ℝ) ≤ 5 * r := by exact_mod_cast hN
          push_cast
          rw [div_le_iff₀ (by positivity)]
          linarith
      · rw [if_neg hj]
        have hx : r - (l + j) = 0 := by omega
        simp [hx]
    · simp [hi]
  · push_neg at hμ
    rw [w756059 g _ r l j hμ, w206539 g U r l j hμ]
    simp

theorem w168436 (g : w566519) (U : Finset ℕ) (n' r l i₀ : ℕ) (ϖ : ℝ≥0)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    (hU : ∀ i ∈ U, i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    ∀ j μ, w200977 g (fun i => if i ∈ U then n' else 0) r l j μ ≠ 0 →
      ∃ i ∈ Finset.Ico i₀ (i₀ + ⌈Real.log (8 / 5) / g.η⌉₊), μ ∈ g.w158275 i := by
  intro j μ w713276
  by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, w494011⟩ := hμ
    rw [w519752 g _ r l j hi w494011] at w713276
    have hiU : i ∈ U := by
      by_contra hiU
      apply w713276
      simp [hiU]
    have hsub := (hU i hiU).2
    have hη := g.w890138
    have hβ := g.w751549
    have hlo : g.β * Real.exp ((i : ℝ) * g.η) < g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (lt_add_one _) hη)) hβ
    have hu := hsub (show g.β * Real.exp (((i : ℝ) + 1) * g.η) ∈ g.w158275 i from Set.right_mem_Ioc.mpr hlo)
    rw [Set.mem_Icc, hϖ] at hu
    have hb : 0 < g.β * Real.exp ((i₀ : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
    refine ⟨i, Finset.mem_Ico.mpr ⟨?_, ?_⟩, w494011⟩
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1) ≤ i₀ := by exact_mod_cast hlt
      have h2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i₀ : ℝ) * g.η) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hη.le)
      have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
      linarith [hu.1]
    · have h1 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * (8 / 5 * Real.exp ((i₀ : ℝ) * g.η)) := by
        linarith [hu.2]
      have h2 := le_of_mul_le_mul_left h1 hβ
      have h3 : 8 / 5 * Real.exp ((i₀ : ℝ) * g.η) = Real.exp (Real.log (8 / 5) + (i₀ : ℝ) * g.η) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [h3, Real.exp_le_exp] at h2
      have h4 : (i : ℝ) + 1 - i₀ ≤ Real.log (8 / 5) / g.η := by
        rw [le_div_iff₀ hη]
        linarith
      have h5 := (h4.trans (Nat.le_ceil _))
      have w911673 : ((i + 1 : ℕ) : ℝ) ≤ ((i₀ + ⌈Real.log (8 / 5) / g.η⌉₊ : ℕ) : ℝ) := by
        push_cast
        linarith
      have h7 := Nat.cast_le.mp w911673
      omega
  · push_neg at hμ
    exact absurd (w756059 g _ r l j hμ) w713276

theorem w773369 (g : w566519) {T : ℝ} (hT : 100 ≤ T) :
    Real.exp (⌈Real.log (8 / 5) / g.η⌉₊ * g.η) ≤ 2 * (1 - 1 / T) := by
  have hη := g.w890138
  have w018422 := g.w551512
  have hx0 : 0 ≤ Real.log (8 / 5) / g.η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hc := Nat.ceil_lt_add_one hx0
  have hx : Real.log (8 / 5) / g.η * g.η = Real.log (8 / 5) := div_mul_cancel₀ _ hη.ne'
  have h1 : (⌈Real.log (8 / 5) / g.η⌉₊ : ℝ) * g.η ≤ Real.log (8 / 5) + g.η := by
    have := mul_le_mul_of_nonneg_right hc.le hη.le
    linarith
  have h2 : Real.exp g.η ≤ 1 + 2 * g.η := by
    have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith)
    rw [abs_of_pos hη] at h
    linarith [le_abs_self (Real.exp g.η - 1)]
  have hT' : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  calc Real.exp (⌈Real.log (8 / 5) / g.η⌉₊ * g.η) ≤ Real.exp (Real.log (8 / 5) + g.η) :=
        Real.exp_le_exp.mpr h1
    _ = 8 / 5 * Real.exp g.η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 * (1 - 1 / T) := by linarith

theorem w777423 (g : w566519) {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) :
    i₀ + ⌈Real.log (8 / 5) / g.η⌉₊ ≤ g.K := by
  have h : ⌈Real.log (8 / 5) / g.η⌉₊ ≤ ⌈Real.log 2 / g.η⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) g.w890138.le)
  omega

end w920300.v359527.w134787.w377994
