module

public import P.M93973

import P.M28240

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (v036057)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w551233
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}
  [W.IsDense]

variable {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G) {G' q x : w583508 W (j + 1)}

include h hG

theorem w211393 (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • w609296 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using
    (w787681.w099306 (h := h) (hG := hG) O (1 - α)).box h hG (hG'.smul h hG α)

theorem w366109 (hG' : O.Lift 1 (w609296 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1)
    (hα' : α' ≤ 1) {E} (hE : w369767 E) : w530770 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E)
      ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * v489123 η := by
  have i : ∫ μ, ((α • w609296 η l) μ * (α' • w609296 η l) μ : ℝ) ∂w099946 p =
      α * α' * v489123 η := by
    rw [← h.w172837.1, ← integral_const_mul]
    congr 1; funext μ
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
  rw [(w211393 h hG hG' hα).w360990 h hG (w211393 h hG hG' hα') hE, i]
  push_cast; ring

theorem w473015 (hq : O.Lift (w452652 η l) (v034202 η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : w369767 E) :
    w225675 (q E) ≤ 2 * l * √(n + 1) := by
  have ψ : ∫ μ, (v034202 η l μ * v034202 η l μ : ℝ) ∂w099946 p ≤
      ∫ μ, (l / 8) ^ 2 * (w609296 η l μ : ℝ) ∂w099946 p := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun μ => by positivity)
      ((Integrable.of_integral_ne_zero
        (by rw [h.w172837.1]; linarith [h.w512593, h.w433810.1])).const_mul _)
      (Eventually.of_forall fun μ => ?_)
    obtain ⟨le, supp⟩ := h.v596775 μ
    rcases eq_zero_or_pos (v034202 η l μ) with z | pos
    · simp only [z, NNReal.coe_zero, mul_zero]; positivity
    · have b : (v034202 η l μ : ℝ) ≤ l / 8 := le.trans (by nlinarith [h.w173977, h.v596482])
      simpa [w609296, supp.1 pos, sq] using mul_self_le_mul_self (NNReal.coe_nonneg _) b
  rw [integral_const_mul, h.w172837.1] at ψ
  have wpos : 0 ≤ v489123 η := by linarith [h.w512593, h.w433810.1]
  have sq : w225675 (q E) ^ 2 ≤ (2 * l * √(n + 1)) ^ 2 := by
    have a : l * (1 + η / 2) ≤ 9 / 8 * l := by nlinarith [h.w173977, h.v596482]
    have A : l * (1 + η / 2) * (l * (1 + η / 2)) ≤ 81 / 64 * l ^ 2 :=
      (mul_self_le_mul_self (by nlinarith [h.w512593, h.v596482]) a).trans_eq (by ring)
    have B : (j : ℝ) * v489123 η ≤ n * (1 / 4) :=
      mul_le_mul (by exact_mod_cast hn) (by linarith [h.w433810.2.1, h.w173977]) wpos (by positivity)
    have C := mul_le_mul A B (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), ← w206583,
      hq.w360990 h hG hq hE, w352282.w018996 h]
    nlinarith [h.v596482, ψ, h.w433810.2.1, h.w173977]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := h.v596482; positivity) sq

theorem w676691 (hG' : O.Lift 1 (w609296 η l) G') (hx : x = w419586 G ∨ x = G') :
    ∃ S, MeasurableSet S ∧ w247121 η l ⊆ S ∧
      O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  rcases hx with rfl | rfl
  · refine ⟨_, .univ, Set.subset_univ _, ?_⟩
    convert (O.v752160 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨_, measurableSet_Ioo, le_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      simp only [w609296, w247121, Pi.smul_apply, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp

theorem w726644 (hq : O.Lift (w452652 η l) (v034202 η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : w247121 η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : w369767 (v908891 E₁ E₂)) :
    w521195 (v812354 p (w070878 p) (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    v036057 W (v384309 η l)
            (v812354 p (w070878 p) (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      w501155 q (fun E => w452652 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.w282144 h hG hS hA hx
  refine ⟨by simpa using (hx.w617778 h hG hE (w070878 p) (w352282.w296191 h).ge
    (w352282.w243658 h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, w501155, w501155, hq'.v633342 h hG hq (ae_eq_refl _) (w418397 hE _).1.v206528]

end w357961.w534253.w357961.w080701.w551233
