module
public import P.M87003
public import P.M45505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w165149.w849296

open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w165149

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w512677 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.w696289.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.w751549
  set K : ℝ := (D.w696289.w056814.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.w696289.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.w696289.w321324 i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have w412822 : (D.w696289.b i m μ : ℝ) = K * D.w696289.a i m μ := by simp [w646399.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, w412822]
    have w350689 : (D.w696289.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.w696289.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.w696289.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.w696289.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul w350689 hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.w696289.a i m μ = 0 := g.w112514 (D.w696289.w877958 i) m hμ
    rw [w412822, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem w833390 (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    w604244 sc.n (D.w696289.b i) = D.w696289.w056814 * w604244 sc.n (D.w696289.a i) := by
  have w847779 : 0 ≤ D.w696289.w056814 := le_trans g.w751549.le D.w696289.w163821
  unfold w604244
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [w646399.b, NNReal.coe_mul, Real.coe_toNNReal _ w847779]
  ring

theorem w945199 (A : Finset (σ₀ ⊕ Unit)) :
    D.w696289.w915440 D.lo A = D.lo * ∑ τ', w604244 sc.n (D.w696289.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', w604244 sc.n (D.w696289.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.w247121 m μ fun h' => h ?_).1
    simp only [w646399.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have w469651 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ) * min D.lo μ / μ) =
      D.lo * (w604244 sc.n (D.w696289.b (none, D.w696289.τ)) - w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), D.w696289.τ))) := by
    unfold w604244
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (w512677 D _ m) (w512677 D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.w696289.b (none, D.w696289.τ) m μ : ℝ) - D.w696289.b (some (.inr D.w696289.j), D.w696289.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.w696289.τ → D.w696289.b (none, τ') = D.w696289.b (some (.inr D.w696289.j), τ') := fun τ' h => by
    funext m μ
    show D.w696289.w056814.toNNReal * D.w696289.a (none, τ') m μ = D.w696289.w056814.toNNReal * D.w696289.a (some (.inr D.w696289.j), τ') m μ
    rw [D.w696289.eq τ' h]
  have w702370 : ∑ τ', w604244 sc.n (D.w696289.b (none, τ')) = w604244 sc.n (D.w696289.b (none, D.w696289.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.w696289.τ, w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => w604244 sc.n (D.w696289.b (none, τ')))
      (Finset.mem_univ D.w696289.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have w678912 : ∑ τ', w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) =
      w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), D.w696289.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.w696289.τ, w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')))
      (Finset.mem_univ D.w696289.τ)).symm
  unfold w646399.w915440
  rw [w469651]
  linear_combination D.lo * w678912 - D.lo * w702370

theorem w955515 : D.w696289.w915440 D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.w696289.w056814 * D.w125775 := by
  rw [w945199, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, w833390, ← Finset.mul_sum]
  unfold v999155.w125775 v999155.w340011
  ring

theorem w711525 : D.w696289.w915440 D.lo ∅ = D.lo * D.w696289.w056814 * D.w340011 := by
  rw [w945199]
  simp only [Finset.sum_empty, mul_zero, add_zero, w833390, ← Finset.mul_sum]
  unfold v999155.w340011
  ring

end w883580.Field.v690086.w993584.w165149.w849296
