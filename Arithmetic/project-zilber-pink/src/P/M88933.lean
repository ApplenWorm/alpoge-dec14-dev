module
public import P.M98476
public import P.M91050
public import P.M45505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w044571
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w382721

theorem w512677 {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
    {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (w696289.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.w751549
  set C : ℝ := (w696289.w056814.toNNReal : ℝ) with hC
  have w819175 : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (w696289.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((w696289.w321324 i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have w412822 : (w696289.b i m μ : ℝ) = C * w696289.a i m μ := by simp [w646399.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, w412822]
    have w350689 : (w696289.a i m μ : ℝ) ≤ 1 := by exact_mod_cast w696289.le_one i m μ
    have ha0 : (0 : ℝ) ≤ w696289.a i m μ := NNReal.coe_nonneg _
    have h1 : (w696289.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul w350689 hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 w819175]
  · have h0 : w696289.a i m μ = 0 := g.w112514 (w696289.w877958 i) m hμ
    rw [w412822, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg w819175 hβ.le) _

end w382721

theorem w172024 {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
    {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)
    (w106705 : 0 < w696289.w056814) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (w054873 : w696289.w875043 lo hi) :
    hi * w501510 sc.n w696289.b ≤
      w696289.w915440 hi ((Finset.univ.erase w696289.j).map Function.Embedding.inr) - w696289.D₁ +
        hi / lo * w696289.w915440 lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have w457901 : ∀ i m μ, (w696289.b i m μ : ℝ) = (w696289.w056814.toNNReal : ℝ) * w696289.a i m μ := fun i m μ => by
    simp [w646399.b]
  have hd : ∀ m μ, ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine w054873 m μ fun h' => h ?_
    rw [w457901, w457901, ← mul_sub, h', mul_zero]
  have hint := fun i m => w382721.w512677 w696289 i m
  have w320702 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) * min hi μ / μ) = w696289.D₁ := by
    unfold w646399.D₁ w217650
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have w040308 : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) * min lo μ / μ) =
      lo * (w604244 sc.n (w696289.b (none, w696289.τ)) - w604244 sc.n (w696289.b (some (.inr w696289.j), w696289.τ))) := by
    unfold w604244
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have w860476 : w696289.w915440 hi ((Finset.univ.erase w696289.j).map Function.Embedding.inr) - w696289.D₁ =
      hi * ∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase w696289.j, ∑ τ', w604244 sc.n (w696289.b (some (.inr b'), τ')) := by
    unfold w646399.w915440
    rw [w320702, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have w827160 : hi / lo * w696289.w915440 lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) +
        hi * (w604244 sc.n (w696289.b (none, w696289.τ)) - w604244 sc.n (w696289.b (some (.inr w696289.j), w696289.τ))) +
        hi * ∑ a', ∑ τ', w604244 sc.n (w696289.b (some (.inl a'), τ')) := by
    unfold w646399.w915440
    rw [w040308, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) +
        (w604244 sc.n (w696289.b (none, w696289.τ)) - w604244 sc.n (w696289.b (some (.inr w696289.j), w696289.τ))) +
        ∑ a', ∑ τ', w604244 sc.n (w696289.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', w604244 sc.n (w696289.b (some (.inr b'), τ')) =
      ∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) +
        ∑ b' ∈ Finset.univ.erase w696289.j, ∑ τ', w604244 sc.n (w696289.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', w604244 sc.n (w696289.b (some (.inr b'), τ')))
      (Finset.mem_univ w696289.j)).symm
  have w749115 : w501510 sc.n w696289.b =
      ∑ τ', w604244 sc.n (w696289.b (none, τ')) + ∑ a', ∑ τ', w604244 sc.n (w696289.b (some (.inl a'), τ')) +
        (∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) +
          ∑ b' ∈ Finset.univ.erase w696289.j, ∑ τ', w604244 sc.n (w696289.b (some (.inr b'), τ'))) := by
    unfold w501510
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have w702370 : ∑ τ', w604244 sc.n (w696289.b (none, τ')) = w604244 sc.n (w696289.b (none, w696289.τ)) +
      ∑ τ' ∈ Finset.univ.erase w696289.τ, w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => w604244 sc.n (w696289.b (none, τ')))
      (Finset.mem_univ w696289.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := w696289.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : w696289.b (none, τ') = w696289.b (some (.inr w696289.j), τ') := by
      funext m μ
      show w696289.w056814.toNNReal * w696289.a (none, τ') m μ = w696289.w056814.toNNReal * w696289.a (some (.inr w696289.j), τ') m μ
      rw [h]
    exact congrArg (w604244 sc.n) hb
  have w678912 : ∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) =
      w604244 sc.n (w696289.b (some (.inr w696289.j), w696289.τ)) +
        ∑ τ' ∈ Finset.univ.erase w696289.τ, w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => w604244 sc.n (w696289.b (some (.inr w696289.j), τ')))
      (Finset.mem_univ w696289.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * w749115 - w860476 - w827160 + hi * w702370 - hi * w678912

end w883580.Field.v690086.w044571
