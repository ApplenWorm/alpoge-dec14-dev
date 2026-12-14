module
public import P.M27192
public import P.M62856
public import P.M06503
public import P.M92700
public import P.M75852

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
variable [w439130.v113175.v080436]
open w903466
section
variable {K : Type} [Field K] [Infinite K] {W : w058570 K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.w439130.v113175.w139130 : ∀ᶠ s : Sc in w439130.v113175.v620471, 0 < s.w109547 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.w109547 16 := by
  filter_upwards [w439130.v113175.w194841 1 (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w687751 4 21 (w439130.v113175.w056155 (by norm_num)) (w439130.v113175.v836415 (by intro _ _; omega))] with s hl w513829
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.w109547; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.w109547 16 := by rw [Sc.w109547, inv_pow]; field_simp; ring
theorem _root_.w439130.v113175.w454882 : ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ {K : Type} [Field K] [Infinite K] (W : w058570 K) [W.IsDense]
    (L : w326873 W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : w131897 → Δ)
    (z : ι → W.M.F) (w545084 : w560912 L.S), v234420 ν s.J⁻¹ → (∀ i, v050344 Z (z i) ∧ w032032 (z i) (s.lam ^ 5) ∧ w225675 (z i) ≤ m) →
    L.v210510 ν (s.w109547 16) z w545084 → w032032 w545084 (s.lam ^ 5) →
    v149832 L ν (s.w109547 16) (s.lam ^ 5) (s.w109547 17) (20 * √(m + 1)) Z z (L.w649606 0 w545084) := by
  filter_upwards [w439130.v113175.split 16 (w439130.v113175.v836415 (by intro _ _; omega)),
    w439130.v113175.w139130,
    w439130.v113175.w194841 1 (w439130.v113175.w056155 (by norm_num))] with s hs ⟨w370961, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z w545084 hν hz h₀ r₀
    Γ _ E x w972207 x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg w305471 w734719 hg
  have hm : 0 ≤ m := (w603083 _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, w032032 (w972207 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.v413367 hν w370961 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x w972207 z x₀ 0 χ w545084 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg w305471 w734719 h₀ r₀ h r
  have close' : dist (L.w649606 0 ξ) (x₀ ⊞₂ L.w649606 0 w545084) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := w419729 L w370961.le g h h hg ⟨_, _, hν, w370961, by positivity, hπ, range⟩ 0
  linarith [w472600 g (x₀ ⊞₂ L.w649606 0 w545084) (L.w649606 0 ξ), dist_comm (L.w649606 0 ξ) (x₀ ⊞₂ L.w649606 0 w545084)]
end w357961.w080701.w565168
