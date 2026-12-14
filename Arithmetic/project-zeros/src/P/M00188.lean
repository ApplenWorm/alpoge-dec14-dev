module

public import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

theorem w814509 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem w188149 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [w814509, ih]; push_cast; ring_nf

theorem w832597 {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (w994276 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, w814509,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (w994276 t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L]

private theorem w580999 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem w386405 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem v804745.mono {x : w560912 L} {R R' : ℝ} (h : v804745 x R) (le : R ≤ R') : v804745 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem v804745.smul {x : w560912 L} {R : ℝ} (h : v804745 x R) (ξ : ℝ≥0) : v804745 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.v720974]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [w767154] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [w927538 hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem v804745.w630759 {x : w560912 L} {R : ℝ≥0} (h : v804745 x R) : x.v311397 R = x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w664324]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem v804745.w847700 {x : w560912 L} {R : ℝ} (h : v804745 x R) (hR : 0 ≤ R) (hm : v296260 L ≤ 1) :
    w225675 x ≤ R := by
  nlinarith [w603083 x, w757145 (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem w299680 (x : w560912 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.v189190 δ 0 hδ).step a ≤ x.step a := by
  rw [w722726, zero_add, sub_zero]
  exact x.anti (w580999 hδ a)

theorem v804745.v189190 {x : w560912 L} {R δ : ℝ} (h : v804745 x R) (hδ : 0 < δ) :
    v804745 (x.v189190 δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [w722726, zero_add, sub_zero]
  · exact h.low _ (by linarith [w386405 hδ a])
  · exact h.high _ (by linarith [w580999 hδ a])

theorem v804745.w375817 {x : w560912 L} {R δ : ℝ} (h : v804745 x R) (hδ : 0 < δ) :
    (range (x.v189190 δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [w722726, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem v804745.w272237 {x : w560912 L} {R δ : ℝ} (h : v804745 x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.v189190 δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.v189190 hδ
  rw [w095602 hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [w722726, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [w722726, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem v804745.w786063 {x : w560912 L} {R φ ε δ : ℝ} (h : v804745 x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (w994276 : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * v296260 L + 2 * K * ε) := by
  have w750954 : 0 ≤ (K : ℝ) * δ := by positivity
  have H := w832597 hδ hφ
    (fun a b => (w517048 fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => w472769 (x.anti hab)) w994276 (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold v296260
  gcongr
  exact sub_le_self _ (w919790 _)

theorem w287306 (hm : v296260 L = 1) (x : w560912 L) (c : ℝ) : dist (x.v933416 c) x = |c| := by
  have hsq : dist (x.v933416 c) x ^ 2 = c ^ 2 := by
    rw [w375710, w773476, w494806, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, w501527, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem w869930 (hm : v296260 L = 1) (x y : w560912 L) : |x.v463997 - y.v463997| ≤ dist x y := by
  have : IsProbabilityMeasure (w663959 x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using w650176 x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (w663959 x y) := (w317781 x y).sub (w039952 x y)
  have w573381 := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (w663959 x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at w573381
  rw [← Real.sqrt_sq dist_nonneg, w375710, w858248 x y, w734201 x y,
    ← integral_sub (w811940 x y) (w495244 x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at w573381
  linarith

theorem w937714 (hm : v296260 L = 1) (x y : w560912 L) : dist x.w219048 y.w219048 ≤ 2 * dist x y := by
  have e : y.w219048 = (y.v933416 (-x.v463997)).v933416 (x.v463997 - y.v463997) := by
    rw [w028171, w560912.w219048]; ring_nf
  calc dist x.w219048 y.w219048 ≤ dist x.w219048 (y.v933416 (-x.v463997)) + dist (y.v933416 (-x.v463997)) y.w219048 :=
        dist_triangle _ _ _
    _ = dist x y + |x.v463997 - y.v463997| := by
        rw [w560912.w219048, w600814, e, dist_comm (y.v933416 (-x.v463997)), w287306 hm]
    _ ≤ 2 * dist x y := by linarith [w869930 hm x y]

end w560912
end w357961
