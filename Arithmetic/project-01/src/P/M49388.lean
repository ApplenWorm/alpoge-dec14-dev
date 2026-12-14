module

public import P.M71507
import P.M02152

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w551233
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j} [W.IsDense]

private theorem w386194 (μ : ℝ) : (w609296 η l μ * w609296 η l μ : ℝ) = w609296 η l μ := by
  by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
private theorem w456829 (D : v873289 W) (h : w478944 p η l) :
    ∫ μ, (v034202 η l μ * v034202 η l μ : ℝ) ∂w099946 p ≤ (η * l / 2) ^ 2 * v489123 η := by
  have m := D.w550038
  rw [D.w288990 (by have := h.w868376; omega)] at m
  have := m.1
  rw [← h.w172837.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((w856684 η l).v425929 m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.v596775 μ
  by_cases hμ : μ ∈ w247121 η l
  · simpa [w609296, hμ, sq] using mul_self_le_mul_self (v034202 η l μ).2 le
  · simp [w609296, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G) {G' q x : w583508 W (j + 1)}
include h hG
theorem w211393 (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • w609296 η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.w099306 h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem w366109 (hG' : O.Lift 1 (w609296 η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : w369767 E) :
    w530770 ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * v489123 η := by
  have prod : ∀ μ, ((α • w609296 η l) μ * (α' • w609296 η l) μ : ℝ) = α * α' * w609296 η l μ := fun μ => by
    rw [← w386194 μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(w211393 h hG hG' hα).w360990 h hG (w211393 h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.w172837.1]
  push_cast
  ring
theorem w473015 (hq : O.Lift (w452652 η l) (v034202 η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : w369767 E) :
    w225675 (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.w079641]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ v489123 η := by linarith [h.w433810.1, h.w512593]
  have w₁ : v489123 η ≤ 1 := by linarith [h.w433810.2.1, h.w173977]
  have R : (w452652 η l * w452652 η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (w452652 η l).2 (by rw [w352282.w018996 h]; nlinarith [h.w173977])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.w512593; positivity) (by nlinarith [h.w173977]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← w206583, hq.w360990 h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((w456829 D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem w676691 (hG' : O.Lift 1 (w609296 η l) G') (hx : x = w419586 G ∨ x = G') : ∃ S, MeasurableSet S ∧ w247121 η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.v752160 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨w247121 η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
theorem w726644 (hq : O.Lift (w452652 η l) (v034202 η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : w247121 η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : w369767 (v908891 E₁ E₂)) :
    w521195 (v812354 p (w070878 p) (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    v036057 W (v384309 η l) (v812354 p (w070878 p) (w501155 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      w501155 q (fun E => w452652 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.w282144 h hG hS hA hx
  refine ⟨by simpa using (hx.w617778 h hG hE _ (w352282.w296191 h).ge (w352282.w243658 h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [w501155, w501155, hq'.v633342 h hG hq .rfl (w418397 hE _).1.v206528]

end w357961.w080701.w551233
