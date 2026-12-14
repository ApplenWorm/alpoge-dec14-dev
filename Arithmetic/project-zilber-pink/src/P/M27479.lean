module
public import P.M90161
import P.M83406
import P.M68759
import P.M36691
import P.M26432
import P.M71103
import P.M88122
import P.M00188
import P.M99878
import P.M96917
import P.M88990
import P.M46035
import P.M52114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w553956
open w357961 w903466 v767560 w080701

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem w136977 : v296260 (h.W.M.Sub Unit) = 1 := by
  rw [w322504.w948958]; exact h.W.mass

theorem w296741 : h.W.v968609 (⊤ : h.W.M.Sub Unit) := v747052.v968609.gen h.W.w558743

theorem w447443 : h.W.v968609 (⊥ : h.W.M.Sub Unit) := v747052.v968609.bot Unit

theorem w943385 (hy : h.w152852 y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.w152852 w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact w296741 h
    · rw [e]; exact w447443 h
    · rw [← e]; exact hy.2 b

theorem w545799 : h.w152852 (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [w560912.w767154]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [w560912.w767154]; split_ifs
    · exact w296741 h
    · exact w447443 h

theorem w141334 (hy : h.w152852 y) : Integrable fun a => h.w445346 (y.step a) := by
  exact w560912.w517048 hy.1 (fun S => h.w445346 S) h.w896942 h.w415814

theorem w488754 (hy : h.w152852 y) : 0 ≤ h.v319926 y := by
  unfold Ext.v319926
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.w587097 _ (hy.2 a)

theorem w973360 : h.v319926 0 = 0 := by
  have e : ∀ a, h.w445346 ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [w560912.w767154]; split_ifs
    · exact h.w415814
    · exact h.w896942
  simp [Ext.v319926, e]

theorem w828727 (g : w354531 v642603) (hy : h.w152852 y) : h.v319926 (h.W.v481252 g y) = h.v319926 y := by
  unfold Ext.v319926
  congr 2
  funext a
  rw [h.W.w372066]
  exact h.w792546 g _ (hy.2 a)

theorem w315560 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.v319926 ((ξ • y).v933416 c) = ξ * h.v319926 y := by
  unfold Ext.v319926
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.w445346 ((((0 : ℝ≥0) • y).v933416 c).step a) = 0 := fun a => by
      rw [w560912.w328518, w560912.v050755, w560912.w276333, ← w560912.v974325, w560912.w767154]; split_ifs
      · exact h.w415814
      · exact h.w896942
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.w445346 (((ξ • y).v933416 c).step a) = h.w445346 (y.step ((a - c) / ξ)) := fun a => by
      rw [w560912.w328518, w560912.w927538 hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.w445346 (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.w445346 (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem w931878 (g : w354531 v642603) (hy : h.w152852 y) : h.w152852 (h.W.v481252 g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.w372066 g y a).symm⟩
  · rw [h.W.w372066]; exact (hy.2 a).v089970 g

theorem w178366 (ξ : ℝ≥0) (c : ℝ) (hy : h.w152852 y) : h.w152852 ((ξ • y).v933416 c) := by
  refine w943385 h hy fun a => ?_
  rw [w560912.w328518]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [w560912.v050755, w560912.w276333, ← w560912.v974325, w560912.w767154]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [w560912.w927538 hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem w717532 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.w152852 y) : h.w152852 (y.v189190 δ θ hδ) := by
  refine w943385 h hy fun a => ?_
  rw [w560912.w722726]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem w646480 (a : ℝ≥0) (hy : h.w152852 y) : h.w152852 (y.v311397 a) := by
  refine w943385 h hy fun b => ?_
  rw [w560912.w664324]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem w939227 (hy : h.w152852 y) (hz : h.w152852 z) : h.w152852 (y ⊞₂ z) := by
  exact ⟨w560912.w372661 hy.1 hz.1, w560912.w534752 (𝒟 := {U | h.W.v968609 U})
    (fun s hs hsub => w322504.w060036 hs hsub) (fun s hs hsub => w322504.w297200 hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem w557188 (hy : h.w152852 y) (a : ℝ≥0) : h.v319926 (y.v311397 a) ≤ h.v319926 y := by
  unfold Ext.v319926
  rw [neg_le_neg_iff]
  refine integral_mono (w141334 h hy) (w141334 h (w646480 h a hy)) fun b => ?_
  simp only [w560912.w664324]
  split_ifs
  · rw [h.w415814]; exact h.w587097 _ (hy.2 b)
  · exact le_rfl
  · rw [h.w896942]; exact h.w587097 _ (hy.2 b)

theorem w277124 (hy : h.w152852 y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.v319926 (y.v189190 δ θ hδ) ≤ h.v319926 y := by
  obtain ⟨θ, hθ, hle⟩ := w560912.w769969 hy.1 hδ (fun S => -h.w445346 S) (by simp [h.w896942])
    (by simp [h.w415814]) (fun a => neg_nonneg.2 (h.w587097 _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.v319926, integral_neg, neg_le_neg_iff] using hle

theorem w865596 (c : ℝ) (y : h.W.M.F) : h.v319926 (y.v933416 c) = h.v319926 y := by
  simpa using w315560 h 1 c y

theorem w251824 (c : ℝ) (hy : h.w152852 y) : h.w152852 (y.v933416 c) := by
  simpa using w178366 h 1 c hy

theorem w714998 (g : w354531 v642603) {R : ℝ} (hy : w032032 y R) : w032032 (h.W.v481252 g y) R := by
  refine ⟨by rw [h.W.w372066, hy.1]; simp, fun a ha => by rw [h.W.w372066, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem v665726 : h.IsRat 0 0 0 := by
  refine ⟨w545799 h, w560912.w745794, ⟨by simp [w560912.w767154], fun a ha => ?_⟩, (w973360 h).le⟩
  rw [w560912.w767154, if_neg (not_le.2 ha)]

theorem v481252 (hr : h.IsRat y R B) (g : w354531 v642603) : h.IsRat (h.W.v481252 g y) R B := by
  refine ⟨w931878 h g hr.fin, ?_, w714998 h g hr.range, ?_⟩
  · rw [h.W.w882102]; exact hr.mean
  · rw [w828727 h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using w178366 h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [w560912.w064075, hr.mean, mul_zero]
  · have e := w315560 h c 0 y
    rw [w560912.w352774] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem w219048 (hy : h.w152852 y) (hR : w032032 y R) : h.IsRat y.w219048 (R + |y.v463997|) (h.v319926 y) := by
  have hr := hR.v933416 (-y.v463997)
  rw [abs_neg] at hr
  exact ⟨w251824 h _ hy, w560912.w432460 (w136977 h) y, hr, (w865596 h _ y).le⟩

theorem v311397 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.v311397 a).w219048 (a + |(y.v311397 a).v463997|) B := by
  exact mono (w219048 (w646480 h a hr.fin) (w199992 a y)) le_rfl ((w557188 h hr.fin a).trans hr.ht)

theorem v189190 (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.w152852 w ∧ w322661 w δ R' ∧ h.v319926 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.v463997| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := w277124 h hr.fin hδ
  have hm := w136977 h
  have hW : y.v804745 R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := w560912.w558228 hδ hW hθ
  set r := y.v189190 δ θ hδ
  refine ⟨r.v933416 (-θ), w251824 h _ (w717532 h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact w032032.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [w865596]; exact hle.trans hr.ht
  · have d1 := w859841.w261769 r (-θ) 0
    have d2 := w560912.w756577 hδ y (θ := θ)
    rw [w560912.w352774, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.v933416 (-θ)) r y
    rw [dist_comm r y] at this
    have w425588 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := w859841.w261769 r (-θ) 0
    have d2 := w560912.w756577 hδ y (θ := θ)
    rw [w560912.w352774, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.v933416 (-θ)) r y
    rw [dist_comm r y] at this
    have w425588 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := w560912.w869930 hm (r.v933416 (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end w883580.Field.w553956
