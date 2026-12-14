module
public import P.M52190

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 MeasureTheory

theorem w566519.w618800 (g : w566519) (i : ℕ) : MeasurableSet (g.w158275 i) := measurableSet_Ioc

theorem w566519.w614677 (g : w566519) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem w566519.w706957 (g : w566519) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ w494011 w257032
  simp only [w566519.w158275, Set.mem_Ioc] at w494011 w257032
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.w890138.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.w751549.le
  linarith [w494011.2, w257032.1]

theorem v088177.w846963 {g : w566519} (S : v088177 g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i₀) :
    S.w870903 μ = S.φ i₀ := by
  unfold v088177.w870903
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ w713276
    have : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (g.w706957 w713276) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem v088177.w214027 {g : w566519} (S : v088177 g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i₀) :
    S.w454197 μ = S.f i₀ := by
  unfold v088177.w454197
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ w713276
    have : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (g.w706957 w713276) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem v088177.w147934 {g : w566519} (S : v088177 g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.w158275 i) :
    S.w870903 μ = 0 := by
  unfold v088177.w870903
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem v088177.w773665 {g : w566519} (S : v088177 g) (s μ : ℝ) :
    S.w870903 μ * min (S.w454197 μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.w158275 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.w846963 hi₀ hμ, S.w214027 hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ w713276
      have : μ ∉ g.w158275 i := fun h' => Set.disjoint_left.mp (g.w706957 w713276) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.w147934 h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem w566519.w203875 (g : w566519) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.w890138]; linarith [g.w551512])
  rw [abs_of_pos g.w890138] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.w551512]⟩

theorem v088177.w569453 {g : w566519} (S : v088177 g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.w158275 i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.w751549 (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem v088177.w113950 {g : w566519} (S : v088177 g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.w158275 i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.w890138
  obtain ⟨w603626, -⟩ := g.w203875
  have hint := S.w569453 s i
  have w974735 := g.w614677 i
  set lo := g.β * Real.exp (i * g.η) with w982414
  have hlo : 0 < lo := mul_pos g.w751549 (Real.exp_pos _)
  have w730263 : g.w158275 i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← w974735]; rfl
  rw [w730263] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with w206037
  have w018247 : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.w438614 i
  have w029106 : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg w029106 hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have w167635 : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [w206037, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 w029106
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [w206037, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 w018247) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have w248352 : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left w603626 hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint w248352 measurableSet_Ioc w167635
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem v088177.w590313 {g : w566519} (S : v088177 g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.w158275 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.w890138
  rw [integral_indicator (g.w618800 i), Measure.restrict_restrict (g.w618800 i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.w158275 i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.w158275 i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.w569453 s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.w618800 i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [w566519.w158275, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.w751549 (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.w113950 hs i
  · have hempty : g.w158275 i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [w566519.w158275, Set.mem_Ioc] at hμ
      rw [g.w614677 i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.w203875
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have w911673 : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem v088177.w314244 {g : w566519} (S : v088177 g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.w870903 μ * min (S.w454197 μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.w464261 hi s P := by
  have w990265 : (fun μ => S.w870903 μ * min (S.w454197 μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.w158275 i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.w773665 s μ
  rw [w990265, integral_finset_sum _ (fun i _ =>
    ((S.w569453 s i).integrable_indicator (g.w618800 i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.w590313 hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, v088177.w464261, Finset.sum_filter]
  ring

end w883580
