module

public import P.M93831
public import P.M38826
public import P.M45505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w513466

open w883580 w357961 w357961.w080701 w903466

private theorem w521996 {g : w566519} {a b : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (w860464 : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have w918091 : (0 : ℝ) ≤ b m μ := (b m μ).2
    have w350689 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast w860464 m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.w112514 ht m hI]
    simp

private theorem w616500 (g : w566519) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.w751549
  have w850534 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.w890138; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le w850534, integral_inv_of_pos hβ (lt_of_lt_of_le hβ w850534)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem w921942 {g : w566519} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.w616240 a) (h1 : ∀ m μ, a m μ ≤ 1) (w860464 : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (w616500 g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact w521996 ht h1 w860464 m hμ

private theorem w534290 {g : w566519} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.w616240 a) (ht' : g.w616240 a') (h1 : ∀ m μ, a m μ ≤ 1)
    (w860464 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have w674330 := w921942 ha ha ht h1 h1 m
  have w399631 := w921942 ha' ha' ht' w860464 w860464 m
  have w514551 := w921942 ha ha' ht h1 w860464 m
  obtain ⟨w542239, w955374⟩ := w616500 g
  have w756327 : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    w674330.add w399631
  rw [← integral_add w674330 w399631, ← integral_const_mul, ← integral_sub w756327 (w514551.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.w112514 ht m hI,
        g.w112514 ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (w756327.sub (w514551.const_mul 2)) (w542239.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, w955374]
        ring

theorem w445450 {g : w566519} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.w616240 a) (ht' : g.w616240 a') (h1 : ∀ m μ, a m μ ≤ 1)
    (w860464 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    w081091 n a a + w081091 n a' a' - 2 * w081091 n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold w081091
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => w534290 ha ha' ht ht' h1 w860464 hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem w579261 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    (J' : w.w514595 sc q a') {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      w081091 sc.n a a + w081091 sc.n a' a' - 2 * w081091 sc.n a a' + 400 * sc.e * sc.T := by
  rw [w903466.v758105]
  have h1 := abs_le.1 (J.w099495 w hX)
  have h2 := abs_le.1 (J'.w099495 w hX)
  have h3 := abs_le.1 (J.w366186 w J' hX)
  have he := sc.w126749
  have hT := sc.w487912
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end w920300.w513466

end
