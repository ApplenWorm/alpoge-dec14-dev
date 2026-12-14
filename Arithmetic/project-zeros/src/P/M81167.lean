module

public import P.M03773
public import P.M64211

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

theorem w057316 (x : w560912 L) (S T : L) :
    w530770 (v777704 S) x + w530770 (v777704 T) x ≤ w530770 (v777704 (S ⊔ T)) x + w530770 (v777704 (S ⊓ T)) x := by
  have i := fun U : L => w164374 U x
  simp only [w881173]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := w919496.w982858 (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [w919496.w391512 (L := L) S T]

theorem w601784 (S T : L) : dist (v777704 S) (v777704 T) = √(w919496.v560712 S T) := by
  rw [← w403311, Real.sqrt_sq dist_nonneg]

theorem w335166 (S T : L) (x : w560912 L) :
    |w530770 (v777704 S) x - w530770 (v777704 T) x| ≤ w225675 x * √(w919496.v560712 S T) := by
  rw [w044525 (v777704 S), w044525 (v777704 T), ← w601784]
  exact w366186 x _ _

theorem w068042 (S : L) {x y : w560912 L} (h : x ≤ y) : w530770 (v777704 S) x ≤ w530770 (v777704 S) y := by
  rw [w881173, w881173]
  exact integral_mono (w164374 S x) (w164374 S y) fun a =>
    sub_le_sub_right (w919496.w543731 (inf_le_inf_left S (h a))) _

theorem w192795 {x y : w560912 L} (h : x ≤ y) (hm : y.v463997 ≤ x.v463997) : x = y := by
  have key := w852331 (w164374 ⊤ x) (w164374 ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (w919496.w543731 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← w881173, ← w881173, w259590, w259590])
  exact w560912.ext (funext fun a => w919496.w088851 (h a) (w304750
    (key.mono fun a ha => by simpa using ha) (w945007 x a)
    (w945007 y a)).ge)

private theorem w157294 (x : w560912 L) (S : L) : w530770 (v777704 S) x ≤ w530770 (v777704 (x.step 0)) x ∧
    (w530770 (v777704 (x.step 0)) x ≤ w530770 (v777704 S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), w919496.w543731 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), w919496.w543731 inf_le_right]
  rw [w881173, w881173]
  refine ⟨integral_mono (w164374 _ x) (w164374 _ x) hle,
    fun h => ?_⟩
  have hae := w852331 (w164374 S x) (w164374 _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (w919496.w088851 inf_le_left (w432727
    (hae.mono fun b hb w055743 => by simpa [w055743.le, inf_eq_left.2 (x.anti w055743.le)] using hb.ge)
    tendsto_const_nhds (w351559 S x 0)))

theorem w383440 (x : w560912 L) (a : ℝ) (S : L) :
    w530770 (v777704 S) x - a * val S ≤ w530770 (v777704 (x.step a)) x - a * val (x.step a) ∧
    (w530770 (v777704 (x.step a)) x - a * val (x.step a) ≤ w530770 (v777704 S) x - a * val S → S ≤ x.step a) := by
  simpa [w744319, w489059, sub_eq_add_neg] using w157294 (x.v933416 (-a)) S

theorem w359561 {x y : w560912 L} (h : ∀ a, 0 ≤ w530770 (v777704 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.v008408 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).v008408 := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [w773403, ← w687610 x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have w674330 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (w663959 x y) :=
    ((w811940 x y).sub (integrable_const c)).pos_part
  have w399631 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (w663959 x y) :=
    (w495244 x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂w663959 x y
      ≤ ∫ p, max (p.1 - c) 0 ∂w663959 x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂w663959 x y :=
        le_add_of_nonneg_right (by rw [← w315221]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂w663959 x y :=
        (integral_add w674330 w399631).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂w663959 x y := integral_mono (w674330.add w399631)
        (((w811940 x y).add (w495244 x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end w357961.w560912.w047084
