module
public import P.M63198
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace w883580
namespace w742362

theorem w567834 {P Q : ℝ} (hP : 0 < P) :
    Integrable ((Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ)) := by
  have h : IntegrableOn (fun μ : ℝ => 1 / μ) (Set.Icc P Q) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hP hx.1)
    exact (continuousAt_const.div continuousAt_id hx0).continuousWithinAt
  exact h.integrable_indicator measurableSet_Icc

theorem w728144 {P Q : ℝ} (hP : 0 < P) (hPQ : P ≤ Q) :
    ∫ μ, (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ = Real.log Q - Real.log P := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hPQ, integral_one_div_of_pos hP (by linarith),
    Real.log_div (by linarith) (by linarith)]

theorem w642369 {P Q : ℝ} (hP : 0 < P) (μ : ℝ) :
    0 ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [Set.indicator_apply]
  split_ifs with h
  · exact le_of_lt (one_div_pos.2 (lt_of_lt_of_le hP h.1))
  · exact le_rfl

theorem w217876 (V : ℝ) : Integrable ((Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ))) := by
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 V) := continuousOn_const.integrableOn_Icc
  exact h.integrable_indicator measurableSet_Icc

theorem w398916 {V : ℝ} (hV : 0 ≤ V) :
    ∫ μ, (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ = V := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hV,
    smul_eq_mul, mul_one, sub_zero]

theorem w361441 (V μ : ℝ) : 0 ≤ (Set.Icc 0 V).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) μ

theorem w585026 (g : w566519) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    g.w771401 i₀ i₁ 0 μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator 1 μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp [w566519.w771401]
  | succ n hn ih =>
    have hs : g.w771401 i₀ (n + 1) 0 μ = g.w771401 i₀ n 0 μ + (g.w158275 n).indicator 1 μ := by
      simp only [w566519.w771401]
      rw [Finset.sum_Ico_succ_top hn]
      simp
    have e1 : g.β * Real.exp (i₀ * g.η) ≤ g.β * Real.exp (n * g.η) := by
      have : (i₀ : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this g.w890138.le))
        g.w751549.le
    have e2 : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp ((n + 1 : ℕ) * g.η) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this g.w890138.le))
        g.w751549.le
    rw [hs, ih, w566519.w158275, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    have hu := congrFun (Set.indicator_union_of_disjoint
      (Set.Ioc_disjoint_Ioc_of_le (le_refl (g.β * Real.exp (n * g.η))) (a := g.β * Real.exp (i₀ * g.η))
        (d := g.β * Real.exp ((n + 1 : ℕ) * g.η))) (1 : ℝ → ℝ≥0)) μ
    rw [← hu, Set.Ioc_union_Ioc_eq_Ioc e1 e2]

theorem w723920 {a I S : ℝ} (ha : a ≤ 1) (hI : I = 0 ∨ I = 1) (hS : S = 0 ∨ S = 1) (w754444 : I ≤ a) :
    (a - S) ^ 2 ≤ (a - I) + |I - S| := by
  rcases hI with rfl | rfl <;> rcases hS with rfl | rfl <;> norm_num <;> nlinarith

theorem w382855 {u U v V μ : ℝ} {c d : Prop} [Decidable c] [Decidable d] (w459517 : u ≤ U) (w012497 : v ≤ V)
    (hc : c ↔ u ≤ μ ∧ μ < v) (hd : d ↔ U < μ ∧ μ ≤ V) :
    |(if c then (1 : ℝ) else 0) - (if d then 1 else 0)| ≤
      (if u ≤ μ ∧ μ ≤ U then 1 else 0) + (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by
  have h0 : (0 : ℝ) ≤ (if u ≤ μ ∧ μ ≤ U then 1 else 0) := by split_ifs <;> norm_num
  have w918091 : (0 : ℝ) ≤ (if v ≤ μ ∧ μ ≤ V then 1 else 0) := by split_ifs <;> norm_num
  by_cases h1 : c <;> by_cases h2 : d
  · rw [if_pos h1, if_pos h2]; norm_num; linarith
  · rw [if_pos h1, if_neg h2]
    have h3 := hc.1 h1
    have hμU : μ ≤ U := by
      by_contra hh
      push Not at hh
      exact h2 (hd.2 ⟨hh, by linarith [h3.2]⟩)
    rw [if_pos ⟨h3.1, hμU⟩]; norm_num; linarith
  · rw [if_neg h1, if_pos h2]
    have h3 := hd.1 h2
    have w995993 : v ≤ μ := by
      by_contra hh
      push Not at hh
      exact h1 (hc.2 ⟨by linarith [h3.1], hh⟩)
    rw [if_pos (show v ≤ μ ∧ μ ≤ V from ⟨w995993, h3.2⟩)]; norm_num; linarith
  · rw [if_neg h1, if_neg h2]; norm_num; linarith

theorem v319441 {β' h μ : ℝ} (hβ : 0 < β') (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β') / h⌋ ↔ β' * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ,
    mul_comm (Real.exp _)]

theorem w710668 {β' h μ : ℝ} (hβ : 0 < β') (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    ⌊Real.log (μ / β') / h⌋ < s ↔ μ < β' * Real.exp (s * h) := by
  rw [← not_le, v319441 hβ hh hμ, not_le]

theorem w338944 {x : ℝ} (hx : x ≤ 1 / 10) : Real.exp x ≤ 10 / 9 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, Real.exp_pos (-x), mul_nonneg (Real.exp_pos x).le (by linarith : (0 : ℝ) ≤ Real.exp (-x) - 9 / 10)]

theorem w622904 {x : ℝ} (hx : -(1 / 10) ≤ x) : 9 / 10 ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

end w742362
end w883580
