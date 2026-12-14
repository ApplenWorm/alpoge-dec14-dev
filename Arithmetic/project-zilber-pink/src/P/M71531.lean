module
public import P.M51399
public import P.M45505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w177750

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086.w993584

theorem w840064 {g : w566519} {a : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.w751549
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have w860464 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.w112514 ht m hI]
    simp

theorem w029934 (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    w604244 n (fun m μ => A.toNNReal * a m μ) = A * w604244 n a := by
  unfold w604244
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : v921748 L} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w711525 (t : ℝ) (w846707 : 0 ≤ t) (ht : t ≤ D.lo) : D.w696289.w915440 t ∅ = t * D.w696289.w056814 * D.w340011 := by
  have w106705 : 0 ≤ D.w696289.w056814 := le_trans g.w751549.le D.w696289.w163821
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.w696289.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    w840064 (D.w696289.w877958 i) (D.w696289.le_one i) (D.w696289.w321324 i).1 m
  have w469651 : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ) * min t μ / μ) =
      t * D.w696289.w056814 * ((∫ μ in Set.Ioi (0 : ℝ), (D.w696289.a (none, D.w696289.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.w696289.a (some (.inr D.w696289.j), D.w696289.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [w646399.b, NNReal.coe_mul, Real.coe_toNNReal _ w106705]
    by_cases hd : (D.w696289.a (none, D.w696289.τ) m μ : ℝ) - D.w696289.a (some (.inr D.w696289.j), D.w696289.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.w247121 m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ) * min t μ / μ) =
      t * D.w696289.w056814 * (w604244 sc.n (D.w696289.a (none, D.w696289.τ)) -
        w604244 sc.n (D.w696289.a (some (.inr D.w696289.j), D.w696289.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => w469651 m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (w604244 sc.n (D.w696289.a (some (.inr D.w696289.j), τ')) - w604244 sc.n (D.w696289.a (none, τ'))) =
      w604244 sc.n (D.w696289.a (some (.inr D.w696289.j), D.w696289.τ)) - w604244 sc.n (D.w696289.a (none, D.w696289.τ)) :=
    Finset.sum_eq_single D.w696289.τ (fun τ' _ h => by simp [D.w696289.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have w749115 : ∀ i, w604244 sc.n (D.w696289.b i) = D.w696289.w056814 * w604244 sc.n (D.w696289.a i) := fun i =>
    w029934 sc.n w106705 (D.w696289.a i)
  unfold w646399.w915440 w196957.w340011
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [w749115]
  rw [← Finset.mul_sum]
  linear_combination t * D.w696289.w056814 * hdiff

end w883580.Field.v690086.w993584.w177750
