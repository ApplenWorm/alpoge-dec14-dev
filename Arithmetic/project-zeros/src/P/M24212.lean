module

public import P.M26907
public import P.M25131
public import P.M27479
public import P.M93714
public import P.M00188
public import P.M88122
public import P.M19347

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

theorem w286308 (w : w883580.Field.v690086.w178017 L) {y z w601901 w794696 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : w521195 (w601901 ⊞₂ w794696))
    (hd₁ : dist y w601901 ≤ ε₁) (hd₂ : dist z w794696 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.w809109 * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.w809109 * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      w225675 (w962033 u) ≤ δ ∧ dist u (w601901 ⊞₂ w794696) ≤ 4 * (w.w809109 + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := w883580.Field.w553956.w136977 w.toExt
  have w221876 : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with w726349
  have w157310 : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one w157310]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with w839225
  have w144612 : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [w144612]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, w144612, ← w726349]; field_simp
  have hB₁ : 0 ≤ B₁ := (w883580.Field.Ext.w488754 w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (w883580.Field.Ext.w488754 w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [w144612, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := w903466.w373261 c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.w847700 hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have w441784 : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := w903466.w373261 c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.w847700 hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← w726349]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have w865293 : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have w783691 : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    w883580.Field.v166225.w334004 w.tov166225 w.w949725.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with w099048
  have w508645 : |y'.v463997| ≤ 2 * δ := by
    have e := w357961.w560912.w869930 hm y' (c • y)
    rw [w357961.w560912.w064075, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have w917482 : |z'.v463997| ≤ 2 * δ := by
    have e := w357961.w560912.w869930 hm z' (c • z)
    rw [w357961.w560912.w064075, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have w978027 : |x.v463997| ≤ 4 * δ := by
    rw [w099048, w357961.w560912.w115079]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := w883580.Field.Ext.IsRat.w219048 h3 h4
  have w536415 : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.w219048 (R + 1) (B₁ + B₂ + w.w809109 * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have w063964 : dist x.w219048 x ≤ 4 * δ := by
    have e := w357961.w560912.w633724 hm x.w219048 x
    rw [w357961.w560912.w549154 hm, dist_self, w357961.w560912.w432460 hm] at e
    have hsq : dist x.w219048 x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp w978027
      nlinarith
    nlinarith [dist_nonneg (x := x.w219048) (y := x)]
  have hdx : dist x (w601901 ⊞₂ w794696) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := w357961.w903466.w539883.w933315 y' z' w601901 w794696
    have t1 := dist_triangle y' (c • y) w601901
    have t2 := dist_triangle (c • y) y w601901
    have w823203 := dist_triangle z' (c • z) w794696
    have w748634 := dist_triangle (c • z) z w794696
    linarith
  have hε' : dist x.w219048 (w601901 ⊞₂ w794696) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, w020529, hud, w974735⟩ :=
    w883580.Field.v690086.w037954.w456798 w hN ⟨x.w219048, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, w020529.mono le_rfl (le_of_eq (by ring)), w974735, hud.trans ?_⟩
  have w916902 : (1 : ℝ) ≤ w.w809109 + 1 := by linarith [w.w949725.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right w916902 (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end w535383

end w920300
