module

public import P.M26065
public import P.M86618
public import P.M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w902350
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

theorem w706957 (g : w566519) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.w158275 a) (g.w158275 b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.w890138.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.w751549.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem w190630 (g : w566519) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : w710799 g f μ ≤ n := by
  classical
  unfold w710799
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun w257032 =>
      Set.disjoint_left.1 (w706957 g hji) w257032 hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem w948050 (g : w566519) (f : ℕ → ℕ) : Measurable (w710799 g f) := by
  unfold w710799
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem w862023 (g : w566519) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.w158275 i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : w710799 g f μ = 0 := by
  classical
  unfold w710799
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases w494011 : μ ∈ g.w158275 i
  · rw [if_pos w494011]
    by_contra hfi
    exact hμ (ht i hfi w494011)
  · exact if_neg w494011

theorem w585122 (g : w566519) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.w158275 i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.w751549
  nlinarith [g.w890138]

theorem w633906 (w506240 : w883580.w356041) {sc : w816080} {g : w566519} {c : ℕ} (hc : 2 ≤ c) (hW : w386538 c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (w156941 : (r : ℝ) ≤ Θ) (w671688 : Θ ≤ sc.T) (w981415 : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ v795985.w533285 P sc.n ϖ (w710799 g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, w611488, w813904, hlo, _, w895748, w223238, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w814361 := g.w751549
  have w458178 := g.w890138
  have w944431 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
  have hβ : sc.T ^ 2 ≤ g.β := w944431.trans w813904
  have w216720 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have w195375 : (1 : ℝ) ≤ g.β := by linarith
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w384177 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ w320978 hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right w814361.le w857782
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) w320978
  have w318454 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) w195375
  have w191897 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (w223238 P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← w895748] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (w191897 P₀ hP₀).trans_le (sc.w694196 P₀ hP₀).2
  have w146394 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left w146394 h0
    linarith
  have w547509 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have w845218 : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have w339800 : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have w865228 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) w611488
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w339800) w458178.le
  have w539582 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (w585122 g i)
    rw [hϖ] at hmem
    obtain ⟨w800715, w974735⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have w076856 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have w550553 : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos w814361 w076856
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at w800715
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 w076856.le) w814361.le
      linarith
    · rw [hsplit] at w974735
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra w112245
        push_neg at w112245
        have := mul_le_mul_of_nonneg_right w112245 w550553.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ w458178).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := w191897 P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right w814361.le w547509
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left w865228 w814361.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, w845218, fun P hP => ⟨?_, ?_, w539582⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [w191897 P hP]
    exact_mod_cast h1
  · exact
      { measurable := w948050 g f
        le := w190630 g hf
        w695988 := fun μ hμ => w862023 g (fun i hfi => (ht i hfi).2) hμ
        w551077 := by
          rw [w506240.1 P]
          exact hIoo P hP }

end w920300.v359527.w902350
