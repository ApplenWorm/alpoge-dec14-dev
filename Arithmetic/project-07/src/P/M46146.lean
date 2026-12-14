module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961

section w496227
variable {μ μ' : Measure ℝ}

private theorem w691844 (s : ℝ) : max s 0 ≤ Real.exp (2 * s) := by
  refine max_le ?_ (Real.exp_pos _).le
  rcases le_total s 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  · linarith [Real.add_one_le_exp (2 * s)]

theorem w445516 [IsFiniteMeasure μ] (h₁ : Integrable (fun t => t) μ)
    (h₂ : Integrable (fun t => Real.exp (2 * t)) μ')
    (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') : Integrable Real.exp μ := by
  set C := ∫ t, Real.exp (2 * t) ∂μ'
  have cut : ∀ c, Integrable (fun t => max (t - c) 0) μ := fun c => (h₁.sub (integrable_const c)).pos_part
  have tail : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ Real.exp (-(2 * c)) * C := fun c => by
    refine (h c).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) (h₂.const_mul _) (ae_of_all _ fun t => ?_)
    exact (w691844 _).trans_eq ((congrArg _ (by ring)).trans (Real.exp_add _ _))
  have bdd : ∀ {s : Set ℝ} (b : ℝ), MeasurableSet s → s ⊆ Iic b → IntegrableOn Real.exp s μ := fun b hs hb =>
    Measure.integrableOn_of_bounded (M := Real.exp b) (measure_ne_top _ _) (by fun_prop)
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun t ht => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hb ht)))
  have w189907 : ∀ j : ℕ, ∫ t in Ico (j + 1 : ℝ) (j + 2), ‖Real.exp t‖ ∂μ ≤
      Real.exp 2 * C * Real.exp (-1) ^ j := fun j => by
    calc _ ≤ ∫ t in Ico (j + 1 : ℝ) (j + 2), Real.exp (j + 2) * max (t - j) 0 ∂μ := by
          refine setIntegral_mono_on (bdd _ measurableSet_Ico fun t ht => ht.2.le).norm
            ((cut j).const_mul _).integrableOn measurableSet_Ico fun t ht => ?_
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (Real.exp_le_exp.2 ht.2.le).trans
            (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_of_le_left (by linarith [ht.1])))
      _ ≤ ∫ t, Real.exp (j + 2) * max (t - j) 0 ∂μ :=
          setIntegral_le_integral ((cut j).const_mul _) (ae_of_all _ fun t => by positivity)
      _ ≤ Real.exp (j + 2) * (Real.exp (-(2 * j)) * C) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (tail j) (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add, mul_right_comm, ← Real.exp_add]
          congr 2
          ring
  have high : IntegrableOn Real.exp (⋃ j : ℕ, Ico (j + 1 : ℝ) (j + 2)) μ :=
    integrableOn_iUnion_of_summable_integral_norm (fun j => bdd _ measurableSet_Ico fun t ht => ht.2.le)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) w189907
        ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _))
  rw [← integrableOn_univ]
  refine ((bdd 1 measurableSet_Iic le_rfl).union high).mono_set fun t _ => ?_
  rcases le_or_gt t 1 with ht | ht
  · exact .inl ht
  · refine .inr (mem_iUnion.2 ⟨⌊t - 1⌋₊, ?_, ?_⟩)
    · linarith [Nat.floor_le (sub_nonneg.2 ht.le)]
    · linarith [Nat.lt_floor_add_one (t - 1)]

theorem w298863 [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h₁ : Integrable (fun t => t) μ) (h₂ : ∀ s, Integrable (fun t => Real.exp (s * t)) μ')
    (mean : ∫ t, t ∂μ = ∫ t, t ∂μ') (h : ∀ c, ∫ t, max (t - c) 0 ∂μ ≤ ∫ t, max (t - c) 0 ∂μ') (n : ℕ) :
    Integrable (fun t => |t| ^ n) μ := by
  have h₁' : Integrable (fun t => t) μ' := by
    simpa using integrable_pow_of_integrable_exp_mul (X := fun t => t) one_ne_zero (h₂ 1) (h₂ (-1)) 1
  have flip : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Integrable (fun t => t) ν → ∀ c,
      ∫ t, max (t - c) 0 ∂ν.map Neg.neg = ∫ t, max (t - -c) 0 ∂ν - (∫ t, t ∂ν + c) := fun ν _ hν c => by
    have e : ∀ t : ℝ, max (-t - c) 0 = max (t - -c) 0 - (t + c) := fun t => by
      rcases le_total (t + c) 0 with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [e]
    have i₁ : Integrable (fun t => max (t - -c) 0) ν := (hν.sub (integrable_const _)).pos_part
    have i₂ : Integrable (fun t => t + c) ν := hν.add (integrable_const c)
    rw [integral_sub i₁ i₂, integral_add hν (integrable_const c)]
    simp
  have up := w445516 h₁ (h₂ 2) h
  have down : Integrable Real.exp (μ.map Neg.neg) := by
    refine w445516 (μ' := μ'.map Neg.neg) ?_ ?_ fun c => ?_
    · exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 h₁.neg
    · exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 (by simpa [Function.comp_def] using h₂ (-2))
    · rw [flip μ h₁, flip μ' h₁', mean]
      exact sub_le_sub_right (h _) _
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at down
  exact integrable_pow_abs_of_integrable_exp_mul (X := fun t => t) one_ne_zero (by simpa using up)
    (by simpa [Function.comp_def] using down) n
end w496227

section w972188
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f g : Ω → ℝ}

structure w972188 (ν : Measure Ω) (f : Ω → ℝ) : Prop where
  w766448 : Measurable f
  int : ∀ n : ℕ, Integrable (fun ω => |f ω| ^ n) ν

namespace w972188
theorem v425929 (h : w972188 ν f) : Integrable f ν :=
  (integrable_norm_iff h.w766448.aestronglyMeasurable).1 (by simpa using h.int 1)

theorem const [IsFiniteMeasure ν] (c : ℝ) : w972188 ν fun _ => c := ⟨measurable_const, fun _ => integrable_const _⟩

theorem add (hf : w972188 ν f) (hg : w972188 ν g) : w972188 ν fun ω => f ω + g ω := by
  have w766448 := hf.w766448.add hg.w766448
  refine ⟨w766448, fun n => (((hf.int n).add (hg.int n)).const_mul (2 ^ (n - 1))).mono'
    (w766448.abs.pow_const n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) n).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) n)

theorem mul (hf : w972188 ν f) (hg : w972188 ν g) : w972188 ν fun ω => f ω * g ω := by
  have w766448 := hf.w766448.mul hg.w766448
  refine ⟨w766448, fun n => ((hf.int (n * 2)).add (hg.int (n * 2))).mono'
    (w766448.abs.pow_const n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), abs_mul, mul_pow, Pi.add_apply, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|f ω| ^ n - |g ω| ^ n), pow_nonneg (abs_nonneg (f ω)) n, pow_nonneg (abs_nonneg (g ω)) n]

variable [IsFiniteMeasure ν]
theorem v121055 (hf : w972188 ν f) (hg : w972188 ν g) : w972188 ν fun ω => f ω - g ω := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem pow (hf : w972188 ν f) (n : ℕ) : w972188 ν fun ω => f ω ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem v078602 {J : Type*} (s : Finset J) {X : J → Ω → ℝ} (h : ∀ j ∈ s, w972188 ν (X j)) :
    w972188 ν fun ω => ∑ j ∈ s, X j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun j hj => h j (by simp [hj]))
end w972188

private theorem w523584 (m : ℕ) (v x : ℝ) : v ^ (2 * m) + 2 * m * (x * v ^ (2 * m - 1)) ≤ (v + x) ^ (2 * m) := by
  have conv : ConvexOn ℝ univ fun t : ℝ => t ^ (2 * m) := (even_two_mul m).convexOn_pow
  have w107538 := hasDerivAt_pow (2 * m) v
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have := conv.slope_le_of_hasDerivAt (mem_univ (v + x)) (mem_univ v) (by linarith) w107538
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    push_cast at this
    linarith
  · simp
  · have := conv.le_slope_of_hasDerivAt (mem_univ v) (mem_univ (v + x)) (by linarith) w107538
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    push_cast at this
    linarith

private theorem w927401 (m : ℕ) (v x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    x * (v + x) ^ (2 * m + 1) ≤ x * v ^ (2 * m + 1) +
      (2 * m + 1) * ((1 + δ) ^ (2 * m) * (x ^ 2 * v ^ (2 * m)) + (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m + 2)) := by
  have even : ∀ t : ℝ, |t| ^ (2 * m) = t ^ (2 * m) := fun t => (even_two_mul m).pow_abs t
  have w641148 : max |v + x| |v| ^ (2 * m) ≤ (1 + δ) ^ (2 * m) * v ^ (2 * m) + (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m) := by
    have w881442 : max |v + x| |v| ≤ |v| + |x| := max_le (abs_add_le _ _) (le_add_of_nonneg_right (abs_nonneg x))
    rw [← even v, ← even x, ← mul_pow, ← mul_pow]
    rcases le_total |x| (δ * |v|) with h | h
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    · have : |v| ≤ δ⁻¹ * |x| := by rwa [le_inv_mul_iff₀ hδ]
      exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have diff := abs_pow_sub_pow_le (v + x) v (2 * m + 1)
  rw [add_sub_cancel_left, Nat.add_sub_cancel] at diff
  calc x * (v + x) ^ (2 * m + 1) = x * v ^ (2 * m + 1) + x * ((v + x) ^ (2 * m + 1) - v ^ (2 * m + 1)) := by ring
    _ ≤ x * v ^ (2 * m + 1) + |x| * (|x| * (2 * m + 1 : ℕ) * max |v + x| |v| ^ (2 * m)) := by
        exact add_le_add_right ((le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left diff (abs_nonneg x)))) _
    _ = x * v ^ (2 * m + 1) + (2 * m + 1) * (x ^ 2 * max |v + x| |v| ^ (2 * m)) := by
        rw [← sq_abs x]; push_cast; ring
    _ ≤ x * v ^ (2 * m + 1) + (2 * m + 1) *
        (x ^ 2 * ((1 + δ) ^ (2 * m) * v ^ (2 * m) + (1 + δ⁻¹) ^ (2 * m) * x ^ (2 * m))) := by gcongr
    _ = _ := by ring

theorem w916028 [IsFiniteMeasure ν] {X V : Ω → ℝ} (hX : w972188 ν X) (hV : w972188 ν V) {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (m : ℕ) (w243281 : ∀ n, ∫ ω, X ω * V ω ^ n ∂ν = 0)
    (var : ∫ ω, X ω ^ 2 * V ω ^ (2 * m) ∂ν = c * ∫ ω, V ω ^ (2 * m) ∂ν) :
    ∫ ω, X ω * (V ω + X ω) ^ (2 * m + 1) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) * (c * ∫ ω, (V ω + X ω) ^ (2 * m) ∂ν) +
      (1 + δ⁻¹) ^ (2 * m) * ∫ ω, X ω ^ (2 * m + 2) ∂ν) := by
  have i₁ := fun n => (hX.mul (hV.pow n)).v425929
  have i₂ := (((hX.pow 2).mul (hV.pow (2 * m))).v425929).const_mul ((1 + δ) ^ (2 * m))
  have i₃ := (hX.pow (2 * m + 2)).v425929.const_mul ((1 + δ⁻¹) ^ (2 * m))
  have w221497 : ∫ ω, V ω ^ (2 * m) ∂ν ≤ ∫ ω, (V ω + X ω) ^ (2 * m) ∂ν := by
    have := integral_mono ((hV.pow (2 * m)).v425929.add ((i₁ (2 * m - 1)).const_mul (2 * m)))
      ((hV.add hX).pow (2 * m)).v425929 fun ω => w523584 m (V ω) (X ω)
    simp only [Pi.add_apply] at this
    rwa [integral_add (hV.pow (2 * m)).v425929 ((i₁ _).const_mul _), integral_const_mul, w243281, mul_zero,
      add_zero] at this
  have i₄ : Integrable (fun ω => (2 * m + 1) * ((1 + δ) ^ (2 * m) * (X ω ^ 2 * V ω ^ (2 * m)) +
      (1 + δ⁻¹) ^ (2 * m) * X ω ^ (2 * m + 2))) ν := (i₂.add i₃).const_mul _
  have main := integral_mono (hX.mul ((hV.add hX).pow (2 * m + 1))).v425929
    ((i₁ (2 * m + 1)).add i₄) fun ω => w927401 m (V ω) (X ω) hδ
  simp only [Pi.add_apply] at main
  rw [integral_add (i₁ _) i₄, w243281, zero_add, integral_const_mul, integral_add i₂ i₃,
    integral_const_mul, integral_const_mul, var] at main
  exact main.trans (by gcongr)

theorem w341382 [IsFiniteMeasure ν] {J : Type*} [Fintype J] {X : J → Ω → ℝ} (hX : ∀ j, w972188 ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (w243281 : ∀ j n, ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ (2 * m) ∂ν =
      c j * ∫ ω, (∑ i, X i ω - X j ω) ^ (2 * m) ∂ν) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, c j) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) + (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) := by
  have hU : w972188 ν fun ω => ∑ i, X i ω := .v078602 _ fun j _ => hX j
  have split : ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν = ∑ j, ∫ ω, X j ω * (∑ i, X i ω) ^ (2 * m + 1) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => ((hX j).mul (hU.pow _)).v425929]
    simp only [← Finset.sum_mul, ← pow_succ']
  rw [split]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [sub_add_cancel] using w916028 (hX j) (hU.v121055 (hX j)) (hc j) hδ m (w243281 j) (var j)
end w972188

theorem w247268 {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m] (q : Set α → ℝ)
    (h0 : ∀ I, MeasurableSet I → 0 ≤ q I) (le : ∀ I, MeasurableSet I → q I ≤ m.real I)
    (add : ∀ I I', MeasurableSet I → MeasurableSet I' → Disjoint I I' → q (I ∪ I') = q I + q I') :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ I, MeasurableSet I → ν.real I = q I := by
  have empty : q ∅ = 0 := by simpa using add ∅ ∅ .empty .empty (by simp)
  have sum : ∀ f : ℕ → Set α, (∀ i, MeasurableSet (f i)) → Pairwise (Function.onFun Disjoint f) →
      HasSum (fun i => q (f i)) (q (⋃ i, f i)) := fun f hf hd => by
    have tail : ∀ n, MeasurableSet (⋃ i, f (i + n)) := fun n => .iUnion fun _ => hf _
    have split : ∀ n, q (⋃ i, f i) = ∑ i ∈ Finset.range n, q (f i) + q (⋃ i, f (i + n)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, Finset.sum_range_succ, add_assoc, ← add _ _ (hf n) (tail (n + 1))
          (disjoint_iUnion_right.2 fun i => hd (by omega)), ← union_iUnion_nat_succ fun i => f (i + n)]
        simp only [zero_add, add_assoc, add_comm 1 n]
    have small : Tendsto (fun n => m.real (⋃ i, f (i + n))) atTop (𝓝 0) := by
      have e : ∀ n, m (⋃ i, f (i + n)) = ∑' i, m (f (i + n)) := fun n =>
        measure_iUnion (fun i j hij => hd (by omega)) fun _ => hf _
      have := ENNReal.tendsto_sum_nat_add (fun i => m (f i)) (by rw [← measure_iUnion hd hf]; exact measure_ne_top _ _)
      simpa only [Measure.real, e, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    rw [hasSum_iff_tendsto_nat_of_nonneg fun i => h0 _ (hf i)]
    have := (squeeze_zero (fun n => h0 _ (tail n)) (fun n => le _ (tail n)) small).const_sub (q (⋃ i, f i))
    simpa only [sub_zero, fun n => (eq_sub_of_add_eq (split n).symm).symm] using this
  let ν := Measure.ofMeasurable (fun I _ => ENNReal.ofReal (q I)) (by simp [empty]) fun f hf hd => by
    rw [← (sum f hf hd).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h0 _ (hf i)) (sum f hf hd).summable]
  have apply : ∀ I, MeasurableSet I → ν I = ENNReal.ofReal (q I) := fun I hI => Measure.ofMeasurable_apply I hI
  exact ⟨ν, ⟨by rw [apply _ .univ]; exact ENNReal.ofReal_lt_top⟩,
    fun I hI => by rw [Measure.real, apply I hI, ENNReal.toReal_ofReal (h0 I hI)]⟩

end w357961
