module

public import P.M05019
public import P.M46757
public import P.M48366
public import P.M54249
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w678738

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w816071 {g : w566519} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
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
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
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


def w352787 (g : w566519) (i₀ kl w202795 : ℕ) : w566519 where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + w202795
  w751549 := mul_pos g.w751549 (Real.exp_pos _)
  w890138 := g.w890138
  w551512 := g.w551512

theorem w291875 {g : w566519} {i₀ kl w202795 : ℕ} (w794563 : kl ≤ i₀) :
    Set.Ioc (w352787 g i₀ kl w202795).β ((w352787 g i₀ kl w202795).β *
      Real.exp ((w352787 g i₀ kl w202795).K * (w352787 g i₀ kl w202795).η)) = w019855 g i₀ kl w202795 := by
  unfold w019855 w352787
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub w794563]
  ring

theorem w291413 {g : w566519} {n i₀ kl w202795 : ℕ} {ε : ℝ} (w794563 : kl ≤ i₀) (hε : 0 < ε) (w316566 : ε ≤ 1 / 10)
    (w407437 : w202795 = ⌈Real.log 2 / g.η⌉₊) (w171090 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    w081091 n (Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))) (Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (w352787 g i₀ kl w202795).β ((w352787 g i₀ kl w202795).β *
      Real.exp ((w352787 g i₀ kl w202795).K * (w352787 g i₀ kl w202795).η)) → Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [w291875 w794563] at hμ
    simp only [Cone.w398937]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.w398937]
    split_ifs
    · by_cases h : μ ∈ w019855 g i₀ kl w202795 <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.w398937]
    split_ifs
    · exact measurable_const.indicator (by unfold w019855; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((w352787 g i₀ kl w202795).K : ℝ) * (w352787 g i₀ kl w202795).η ≤ ε⁻¹ := by
    have hη := g.w890138
    have w387727 := g.w551512
    have w513758 : (10 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    have w308160 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
    have w239942 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have w667311 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [w171090]
      exact Nat.ceil_lt_add_one (div_nonneg w308160 hη.le)
    have w009678 : (w202795 : ℝ) < Real.log 2 / g.η + 1 := by
      rw [w407437]
      exact Nat.ceil_lt_add_one (div_nonneg w746835 hη.le)
    show ((kl + w202795 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold w081091
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.w398937 n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (w816071 hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem w464923 {w : w883580.w178017} {sc sc' : w816080} {g : w566519} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl w202795 : ℕ} (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (hT : w648824.w841544 sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.w514595 sc' q (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))))
    {Z : w131897 → ZMod q} (w512847 : w369767 Z) : w225675 (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨w017283, -, w251178⟩ := hT
  have w387345 := (w648824.w662499.small sc'.T sc'.e w017283 w251178).1
  have h1 := (abs_le.1 (J.w099495 w w512847)).2
  have h2 := w291413 (n := sc'.n) hS.w585913 hS.ε_pos hS.w421817 hS.w510850 hS.w875444
  have hΘ := hS.w076532
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.w649033 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : w225675 (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := w603083 (J.Y Z)
  nlinarith

theorem w065008 {w : w883580.w178017} {sc sc' : w816080} {g : w566519} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl w202795 : ℕ} (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (hT : w648824.w841544 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))))
    (j : w536022 κ m → Fin (m + 1)) (Z : w131897 → ∀ α : w536022 κ m, ZMod (Q' (j α))) (w512847 : ∀ α, w369767 fun o => Z o α) :
    w225675 (w381257 Finset.univ fun α : w536022 κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (w920300.w739628.w870740 _ _).trans ?_
  have hΘ := hS.w076532
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hκ := hS.w823281
  have w038678 : ∀ α : w536022 κ m, w225675 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [w889675]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (w464923 hS hT hn (K (j α)) (w512847 α)) (w603083 _) (by linarith)
  have w428159 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have w619423 : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have w747348 : Θ + 1 ≤ 2 * Θ := by linarith
    have w423507 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : w536022 κ m, w225675 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : w536022 κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => w038678 α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right w428159 (by positivity)
    _ ≤ Θ ^ 5 := w619423

theorem w178351 {w : w883580.w178017} {sc sc' : w816080} {g : w566519} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl w202795 : ℕ} (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (hT : w648824.w841544 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.w514595 sc' (Q' i) (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0))))
    (v : v617641) (X : w131897 → w231710 (κ := κ) Q') (hX : w369767 X) :
    w225675 ((w117314 (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact w065008 hS hT hn K (fun α => α.2) (fun o => v516095 b (X o))
      ((w834876 (E := fun α o => v516095 (κ := κ) b (X o) α)).1
        (v477383.w723595 (w322240 (w958524 b)) X hX)).1
  | none =>
    exact w065008 hS hT hn K (fun α => Fin.rev α.2) (fun o => w907778 (X o))
      ((w834876 (E := fun α o => w907778 (X o) α)).1
        (v477383.w723595 (w322240 w565681) X hX)).1

end w920300.Filter.w678738
