module
public import P.M52190
public import P.M38826

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
namespace w883580
open w357961

theorem w566519.w926261 (g : w566519) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have hη := g.w890138
  have hβ := g.w751549
  constructor
  · calc g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
      _ < μ := h₁
  · calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h₂
      _ ≤ g.β * Real.exp (g.K * g.η) := by
          have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
          gcongr

theorem w566519.w112514 (g : w566519) {a : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a) (m : ℕ) {μ : ℝ}
    (hμ : μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) : a m μ = 0 :=
  ht.2 m μ fun i hi hmem => hμ (g.w926261 hi hmem)

theorem w025629 {g : w566519} {a : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.w751549
  have w850534 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.w890138; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have w860464 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, g.w112514 ht m hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have w029106 : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg w029106]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le w850534, integral_inv_of_pos hβ (lt_of_lt_of_le hβ w850534)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

theorem w796912 {g : w566519} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) : w081091 n a a ≤ n * (g.K * g.η) := by
  unfold w081091
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η : ℝ) :=
        Finset.sum_le_sum fun m _ => w025629 ht h1 hm m
    _ = n * (g.K * g.η) := by simp

end w883580
