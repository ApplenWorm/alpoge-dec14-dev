module

public import P.M37220

import P.M38452

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}
  [W.IsDense]

theorem w787681.w439396 (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
    {q : w583508 W (j + 1)} (hq : O.Lift (w452652 η l) (v034202 η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • v034202 η l)
      (v551651 W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.v596482]
  have hR : l ≤ (w452652 η l : ℝ) := by
    rw [w452652, Real.coe_toNNReal _ (by unfold v579514; nlinarith [h.w512593, h.v596482])]; unfold v579514
    nlinarith [h.w512593, h.v596482]
  refine w115140.w265756 h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(w452652 η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.v596775 μ).1, h.w173977, h.w512593]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.v596775 μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem w787681.w125113 (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
    {q : w583508 W (j + 1)} (hq : O.Lift (w452652 η l) (v034202 η l) q) :
    ∃ G', O.Lift 1 (w609296 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, w369767 L →
      dist (v551651 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.v596482]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • v034202 η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • v551651 W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.w439396 h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - w609296 η l μ) ^ 2 ∂w099946 p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - w609296 η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • w609296 η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (w115140.w494525 h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := w003433 h hG lim (w856684 η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (w115140.w099771 h hG (O.w439396 h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (w115140.w494525 h hρ)⟩

theorem w787681.Lift.v392561 {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
    {G' : w583508 W (j + 1)} (hG' : O.Lift 1 (w609296 η l) G') : w767388 D η l (j + 1) G' := by
  refine ⟨hG'.w228972, fun β E hE => hG'.v791575 h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : v201174 D η l j 1 (w609296 η l) E = w744239 D η l (j + 1) E := by
      refine w660159 fun i hi => congrArg (D.w173384 · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [w115140.w979702 (γ := w609296 η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.w305471 E hE
  · rw [hG'.v296260 h hG hE, h.w172837.1]; push_cast; ring
  · exact hG.w497475 h hG'.w228972 (by simpa using hG'.le)
      (by simpa using (w099306 h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (v752160 O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end w357961.w534253.w357961.w080701
