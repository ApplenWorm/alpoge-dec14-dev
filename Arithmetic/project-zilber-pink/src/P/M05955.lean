module
public import P.M37276
public import P.M45975
public import P.M95172
public import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w166123
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.Cone.w724165

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem w016541 : MeasurableSet (v383305 p) := by
  unfold w357961.w560388.v383305
  exact measurableSet_Ioo

theorem w929893 (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem w740247 {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem w349137 {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem w364148 (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => w322081 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (w780836 N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem w752263 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (w975879 N d m) := by
  unfold w975879
  exact measurable_real_toNNReal.mul ((w364148 N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem w706431 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (w975879 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold w975879
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (w442408 N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem w725246 (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(w975879 N d' m μ : ℝ) - w975879 N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold w975879
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (w780836 N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem w931165 (m : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (w418272 N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + w441589 N (a - c) m μ) / 2 := by
  simp only [w418272, w883580.v036057, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem w461803 (m : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (w994188 N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - w441589 N (a - c) m μ) 0 / 2 := by
  simp only [w994188, w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem w246944 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ v383305 p, |f μ| ≤ C) :
    IntegrableOn f (v383305 p) (w099946 p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem w016541 fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem w699726 (ha : ∀ v, w849085 n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose w672824 w674354 using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (w672824 v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (w674354 v m μ)⟩

theorem w713241 (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem w575582 (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (w975879 N (a - c) m μ : ℝ) ^ 2 - (w441589 N (a - c) m μ : ℝ) ^ 2) (v383305 p) (w099946 p) := by
  obtain ⟨B, -, hB⟩ := w699726 (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine w246944 (((w752263 hd).coe_nnreal_real.pow_const 2).sub
    ((w251014 ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := w083076 hμ
  have hs := (w706431 (N := N) (a - c) m μ).trans ((w713241 m μ).trans (hB m μ))
  have hi := (w433824 (N := N) (a - c) m h0.le).trans ((w713241 m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (w975879 N (a - c) m μ)
  have w802658 := NNReal.coe_nonneg (w441589 N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem w803118 {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem w736066 {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ v383305 p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    w521941 p n X' X ≤ n * (C * (w099946 p).real Set.univ) := by
  unfold w521941
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold w629832
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [w883580.v036057, Set.indicator_of_notMem hμ, hC]

theorem w226127 (f : ℝ → ℝ≥0) : w025060 p (w883580.v036057 p f) (w883580.v036057 p f) = ∫ μ in v383305 p, (f μ : ℝ) ^ 2 ∂w099946 p := by
  unfold w025060 w883580.v036057
  rw [← integral_indicator w016541]
  congr 1
  funext μ
  by_cases h : μ ∈ v383305 p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem w661693 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, w849085 n (a' v)) →
      (∀ v, w849085 n (c' v)) → (∀ v i, ∀ μ ∈ v383305 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ v383305 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |w401640 p n N a' c' - w401640 p n N a c| ≤ K * δ ∧
        w521941 p n (w418272 N a' c') (w418272 N a c) ≤ K * δ ∧ w521941 p n (w994188 N a' c') (w994188 N a c) ≤ K * δ := by
  obtain ⟨w053045, w491672, hBs⟩ := w699726 (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((w099946 p).restrict (v383305 p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (w099946 p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * w053045 + N.card) * ((w099946 p).restrict (v383305 p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (w099946 p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ w752278
  have hK1 : 0 ≤ 2 * n * N.card * (2 * w053045 + N.card) * ((w099946 p).restrict (v383305 p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (w099946 p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have w223204 : ∀ m, ∀ μ ∈ v383305 p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => w349137 fun v _ => by
      obtain ⟨h1, h2⟩ := w752278 v m μ hμ
      rw [hsub, hsub]
      refine (w929893 _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ v383305 p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (w349137 fun v _ => ?_)
    obtain ⟨h1, h2⟩ := w752278 v m μ hμ
    have w860464 := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [w860464.1, w860464.2, h2'.1, h2'.2]
  have w779249 : ∀ m, ∀ μ ∈ v383305 p, |(w441589 N (a' - c') m μ : ℝ) - w441589 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (w597969 _ _ m m μ).trans (w223204 m μ hμ)
  have w589855 : ∀ m, ∀ μ ∈ v383305 p, |(w975879 N (a' - c') m μ : ℝ) - w975879 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (w725246 _ _ m μ).trans (w223204 m μ hμ)
  have w631915 : ∀ m, ∀ μ ∈ v383305 p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ w053045 + N.card := fun m μ hμ => by
    refine (w713241 m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (w752278 v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ v383305 p, |((w975879 N (a' - c') m μ : ℝ) ^ 2 - (w441589 N (a' - c') m μ : ℝ) ^ 2) -
      ((w975879 N (a - c) m μ : ℝ) ^ 2 - (w441589 N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * w053045 + N.card)) := fun m μ hμ => by
    have h0 := (w083076 hμ).le
    have w600512 := (w713241 (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := w740247 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (w589855 m μ hμ)
      (add_le_add ((w706431 _ m μ).trans (w631915 m μ hμ)) ((w706431 _ m μ).trans w600512))
    have e2 := w740247 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (w779249 m μ hμ)
      (add_le_add ((w433824 _ m h0).trans (w631915 m μ hμ)) ((w433824 _ m h0).trans w600512))
    have w791086 := abs_le.mp e1
    have w376330 := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [w791086.1, w791086.2, w376330.1, w376330.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold w401640
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in v383305 p, ((w975879 N (a' - c') m μ : ℝ) ^ 2 - (w441589 N (a' - c') m μ : ℝ) ^ 2) ∂w099946 p) -
          ∫ μ in v383305 p, ((w975879 N (a - c) m μ : ℝ) ^ 2 - (w441589 N (a - c) m μ : ℝ) ^ 2) ∂w099946 p| ≤
        2 * (N.card * (2 * δ) * (2 * w053045 + N.card)) * ((w099946 p).restrict (v383305 p)).real Set.univ := fun m _ => by
      rw [← integral_sub (w575582 ha' hc' m) (w575582 ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem w016541
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (w736066 (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      w803118 hk hδ hδ1 ?_).trans ?_
    · rw [w931165 m hμ, w931165 m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (w779249 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (w736066 (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      w803118 hk hδ hδ1 ?_).trans ?_
    · rw [w461803 m hμ, w461803 m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (w779249 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem w694056 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    v376252 p n (w418272 N a c) (w418272 N a c) + v376252 p n (w994188 N a c) (w994188 N a c) + w401640 p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (w975879 N (a - c) m μ : ℝ) ^ 2) ∂w099946 p := by
  obtain ⟨w672824, -, w674354⟩ := w699726 (N := N) ha
  obtain ⟨w708367, -, hBc⟩ := w699726 (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ w672824 + w708367 := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (w674354 m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ v383305 p, (w441589 N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (w544224 (N := N) (a := a) (c := c) m (w083076 hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ v383305 p, (w994188 N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - w441589 N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [w461803 m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have w351207 : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have w934791 : ∀ m, Measurable (w418272 N a c m) := fun m => by
    simp only [w418272, w883580.v036057]
    exact (((w351207 m).add (w251014 ha hc m)).div_const 2).indicator w016541
  have w618577 : ∀ m, Measurable (w994188 N a c m) := fun m => by
    simp only [w994188, w883580.v036057]
    exact (((w351207 m).sub (w251014 ha hc m)).div_const 2).indicator w016541
  have w050955 : ∀ m, IntegrableOn (fun μ => (w418272 N a c m μ : ℝ) ^ 2) (v383305 p) (w099946 p) := fun m =>
    w246944 ((w934791 m).coe_nnreal_real.pow_const 2) ((w672824 + w708367) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), w931165 m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (w441589 N (a - c) m μ)
      nlinarith
  have w203848 : ∀ m, IntegrableOn (fun μ => (w994188 N a c m μ : ℝ) ^ 2) (v383305 p) (w099946 p) := fun m =>
    w246944 ((w618577 m).coe_nnreal_real.pow_const 2) ((w672824 + w708367) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (w441589 N (a - c) m μ)
      nlinarith
  simp only [v376252, w401640, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (w418272 N a c m μ : ℝ) ^ 2 + (w994188 N a c m μ : ℝ) ^ 2) (v383305 p) (w099946 p) :=
    (w050955 m).add (w203848 m)
  rw [w226127, w226127, ← integral_const_mul, ← integral_add (w050955 m) (w203848 m),
    ← integral_add hAC ((w575582 ha hc m).const_mul _)]
  refine setIntegral_congr_fun w016541 fun μ hμ => ?_
  rw [w931165 m hμ, hC m μ hμ]
  ring

end w883580.Cone.w166123
