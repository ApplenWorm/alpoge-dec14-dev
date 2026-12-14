module

public import P.M08425
public import P.M62856

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w565168
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w565168
open w903466

theorem w472600 {X : Type} [MetricSpace X] [MulAction w328301 X] [IsIsometricSMul w328301 X] (g : w328301)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : w058570 K} {ι Δ : Type} [Fintype ι]

def v149832 (L : w326873 W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : w131897 → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : w131897 → Γ) (x w972207 : ι → W.M.F) (x₀ : W.M.F) (χ : w560912 L.S) (g : w328301)
    (δ : ℝ), w369767 E → Indep E Z →
    (∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ w032032 (w972207 i) R ∧ dist (w972207 i) (x i) ≤ τ) → w521195 x₀ →
    v050344 E x₀ → w032032 χ R → L.w991640 χ ≠ ∞ → ϑ * (L.w991640 χ).toReal ≤ 1 →
    (∀ i, dist (L.w649606 (ν i) χ) (x i) ≤ 3) → dist (L.w649606 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (w972207 i ⊞₂ z i)) (w972207 i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem w139130 :
    ∀ᶠ s : Sc in v620471, 0 < s.w109547 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.w109547 16 := by
  filter_upwards [w194841 1, w687751 4 21] with s hl w513829
  refine ⟨by unfold Sc.w109547; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.w109547 16 := by rw [Sc.w109547, inv_pow]; field_simp; ring

theorem w454882 : ∀ᶠ s : Sc in v620471, ∀ {K : Type} [Field K] [Infinite K] (W : w058570 K)
    [W.IsDense] (L : w326873 W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : w131897 → Δ) (z : ι → W.M.F) (w545084 : w560912 L.S), v234420 ν s.J⁻¹ →
    (∀ i, v050344 Z (z i) ∧ w032032 (z i) (s.lam ^ 5) ∧ w225675 (z i) ≤ m) →
    L.v210510 ν (s.w109547 16) z w545084 → w032032 w545084 (s.lam ^ 5) →
    v149832 L ν (s.w109547 16) (s.lam ^ 5) (s.w109547 17) (20 * √(m + 1)) Z z (L.w649606 0 w545084) := by
  filter_upwards [_root_.w357961.w534253.w357961.w080701.split 16, w139130, w194841 1] with s sp ⟨pos, w308160, w405013⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z w545084 hν hz h₀ r₀
  intro Γ _ E x w972207 x₀ χ g δ hE hi hx n₀ f₀ hχ fin w954968 w305471 w734719 hg
  have hm : 0 ≤ m := (w603083 _).trans (hz (Classical.arbitrary ι)).2.2
  have w501155 : ∀ i, w032032 (w972207 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, w423520⟩ := L.v413367 hν pos (by positivity) w405013 _ w501155
  have sq := sp W L ν (s.w109547 16) (s.lam ^ 5) m E Z x w972207 z x₀ 0 χ w545084 ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin w954968 w305471 w734719 h₀ r₀ hξ w423520
  have w575121 := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := w419729 L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, w405013, w501155⟩ 0
  linarith [w472600 g (x₀ ⊞₂ L.w649606 0 w545084) (L.w649606 0 ξ), dist_comm (L.w649606 0 ξ) (x₀ ⊞₂ L.w649606 0 w545084)]

end w357961.w534253.w357961.w080701.w565168
