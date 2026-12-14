module

public import P.M65303
public import P.M45489

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w572385
open w357961 w357961.w080701 w357961.w560388 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem w946231 (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold w441589
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have w532320 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have w660186 : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact w660186
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem w816044 (hk : 3 ≤ N.card) {w139207 lo hi : ℝ} (m : ℕ) (μ : ℝ) (w536209 : (a m μ : ℝ) ≤ w139207)
    (hca : c m μ ≤ a m μ)
    (w328243 : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) :
    N.card * lo * (a m μ : ℝ) - w139207 ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - w441589 N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have w578897 : 1 ≤ N.card := by omega
  have w370123 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have w306264 : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : w441589 N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := w946231 (N := N) (a := a) (c := c) w578897 m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ w139207 ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨w573652, w491374⟩, w110546, w469865⟩ := w328243 hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo w573652
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have w058356 : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have w352744 : 2 * μ ≤ N.card * D := by
      have w306636 : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ w306636] at w110546
      linarith
    have hG : (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold w441589
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [w058356, min_eq_left w469865]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have w912953 : w441589 N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have w159613 : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal w573652), Real.coe_toNNReal _ hlo.le]
    rw [w159613, NNReal.coe_div, NNReal.coe_sub w912953, hG, hsum]
    norm_num
    have w894817 : lo * μ ≤ w139207 ^ 2 := by nlinarith
    nlinarith

private theorem w515337 : MeasurableSet (v383305 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (w925589 (p := p)).1.1

private theorem w350915 {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (w883580.v036057 p f μ : ℝ)) (w099946 p) := by
  have := w883580.v589840.w548934 (p := p)
  have hm : Measurable fun μ => (w883580.v036057 p f μ : ℝ) := (hf.indicator w515337).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ w883580.v036057 p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem w452266 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ) (w099946 p) := by
  have := w883580.v589840.w548934 (p := p)
  have hm : Measurable fun μ => (w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ :=
    ((hf.indicator w515337).coe_nnreal_real).mul ((hg.indicator w515337).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (w883580.v036057 p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ, hB]
  have h2 : (w883580.v036057 p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem w251014 (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (w441589 N ((fun _ => a) - fun _ => c) m) := by
  unfold w441589
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem w496684 (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - w441589 N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := w251014 (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem w271435 (w960052 : ∀ m, Measurable (a m)) (w171211 : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {w139207 lo hi : ℝ} (w536209 : ∀ m μ, (a m μ : ℝ) ≤ w139207) (hca : ∀ m μ, c m μ ≤ a m μ)
    (w328243 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (m : ℕ) :
    N.card * lo * w254600 p (w883580.v036057 p (a m)) - w139207 ^ 2 * Real.log p ≤
      lo * w254600 p (w883580.v036057 p (w994188 N (fun _ => a) (fun _ => c) m)) +
        w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := w883580.v589840.w548934 (p := p)
  have w578897 : 1 ≤ N.card := by omega
  have w370123 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have w354103 : 0 ≤ w139207 := (NNReal.coe_nonneg _).trans (w536209 0 0)
  have hG : ∀ μ, (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * w139207 := fun μ => by
    refine (w946231 w578897 m μ).trans (mul_le_mul_of_nonneg_left ?_ w370123)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [w536209 m μ]
  have hS : ∀ μ, (w994188 N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * w139207) := fun μ => by
    unfold w994188
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * w139207) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := w536209 m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * w139207) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - w441589 N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have w351207 : Measurable (w994188 N (fun _ => a) (fun _ => c) m) :=
    (w496684 (N := N) w960052 w171211 m).indicator w515337
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have w674330 := w350915 (p := p) (w960052 m) (w536209 m)
  have w399631 := w350915 (p := p) w351207 hS
  have w514551 := w452266 (p := p) (w251014 (N := N) w960052 w171211 m) hmM hG hM
  have hconst : ∫ _μ, w139207 ^ 2 ∂w099946 p = w139207 ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, w883580.v589840.w955577]
    ring
  unfold w254600 w025060
  calc N.card * lo * ∫ μ, (w883580.v036057 p (a m) μ : ℝ) ∂w099946 p - w139207 ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (w883580.v036057 p (a m) μ : ℝ) - w139207 ^ 2) ∂w099946 p := by
        rw [integral_sub (w674330.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (w883580.v036057 p (w994188 N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            w883580.v036057 p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂w099946 p := by
        refine integral_mono ((w674330.const_mul _).sub (integrable_const _)) ((w399631.const_mul _).add w514551) fun μ => ?_
        by_cases hμ : μ ∈ v383305 p
        · simp only [w994188, w883580.v036057, Set.indicator_of_mem hμ]
          exact w816044 hk m μ (w536209 m μ) (hca m μ) (w328243 m μ) hlo hlh hhi
        · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg w139207]
    _ = _ := by rw [integral_add (w399631.const_mul _) w514551, integral_const_mul]

private theorem w971781 {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    w254600 p (w883580.v036057 p f) ≤ B * Real.log p := by
  have := w883580.v589840.w548934 (p := p)
  have hc : ∫ _μ, B ∂w099946 p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, w883580.v589840.w955577]
    ring
  unfold w254600
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact hf μ
  · simp [w883580.v036057, Set.indicator_of_notMem hμ, hB]

theorem w831547 {n : ℕ} (ha : w849085 n a) (hc : w849085 n c) {T w139207 lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (w536209 : ∀ m μ, (a m μ : ℝ) ≤ w139207)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) :
    N.card * lo * v296260 p n a - 10 * w139207 ^ 2 * T ≤
      (lo.toNNReal : ℝ) * v296260 p n (w994188 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m))
          (w883580.v036057 p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * w188621 p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have w578897 : 1 ≤ N.card := by omega
  have w370123 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have w354103 : 0 ≤ w139207 := (NNReal.coe_nonneg _).trans (w536209 0 0)
  have w463900 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    w271435 (N := N) (p := p) ha.1 hc.1 hk w536209 hca w328243 hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have w749115 : v296260 p n a = ∑ i ∈ Finset.range n, w254600 p (w883580.v036057 p (a i)) := rfl
  have w929302 : v296260 p n (w994188 N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, w254600 p (w883580.v036057 p (w994188 N (fun _ => a) (fun _ => c) i)) := rfl
  have w831488 : (n : ℝ) * (w139207 ^ 2 * Real.log p) ≤ w139207 ^ 2 * T := by nlinarith [sq_nonneg w139207]
  have w998494 : w188621 p n N (fun _ => a) (fun _ => c) ≤ N.card * w139207 * T := by
    unfold w188621
    calc ∑ m ∈ Finset.range n, w254600 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * w139207 * Real.log p := Finset.sum_le_sum fun m _ =>
          w971781 (by positivity) fun μ => (w946231 w578897 m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [w536209 m μ])
      _ = N.card * w139207 * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * w139207 * T := by gcongr
  have hL2 : 3 * lo * w188621 p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * w139207 ^ 2 * T := by
    have w053627 : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ w053627]
    have h1 : 3 * lo * w188621 p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * w139207 * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * w139207 * (N.card - 2) := by nlinarith
    have w618193 : 0 ≤ w139207 * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * w254600 p (w883580.v036057 p (w994188 N (fun _ => a) (fun _ => c) x)) =
      lo * v296260 p n (w994188 N (fun _ => a) fun _ => c) := by rw [w929302, Finset.mul_sum]
  rw [hC, ← w749115] at hsum
  linarith

end w883580.w572385
