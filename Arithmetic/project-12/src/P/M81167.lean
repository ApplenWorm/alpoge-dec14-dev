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
  have int := fun U => w164374 U x
  simp only [w881173]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := w919496.w982858 (x.step a) S T
  have h₂ := w919496.w391512 S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem w601784 (S T : L) : dist (v777704 S) (v777704 T) = √(w919496.v560712 S T) := by
  rw [← w403311, Real.sqrt_sq dist_nonneg]

theorem w335166 (S T : L) (x : w560912 L) :
    |w530770 (v777704 S) x - w530770 (v777704 T) x| ≤ w225675 x * √(w919496.v560712 S T) := by
  rw [w044525 _ x, w044525 _ x, ← w601784]
  exact w366186 x _ _

private theorem w008836 (S : L) {x y : w560912 L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (w472769 (inf_le_inf_left S (h a))) _

theorem w068042 (S : L) {x y : w560912 L} (h : x ≤ y) : w530770 (v777704 S) x ≤ w530770 (v777704 S) y := by
  rw [w881173, w881173]
  exact integral_mono (w164374 S x) (w164374 S y) (w008836 S h)

theorem w192795 {x y : w560912 L} (h : x ≤ y) (hm : y.v463997 ≤ x.v463997) : x = y := by
  rw [← w259590, ← w259590, w881173, w881173] at hm
  have ae := w852331 (w164374 ⊤ x) (w164374 ⊤ y)
    (.of_forall (w008836 ⊤ h)) hm
  refine w014939 (Measure.dense_of_ae ae) fun a ha => w919496.w088851 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem w881159 (x : w560912 L) (S : L) : w530770 (v777704 S) x ≤ w530770 (v777704 (x.step 0)) x ∧
    (w530770 (v777704 (x.step 0)) x ≤ w530770 (v777704 S) x → S ≤ x.step 0) := by
  have int := fun U => w164374 U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (w472769 inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (w472769 inf_le_right) _
  simp only [w881173]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := w852331 (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (w919496.w427529 (by rw [w919496.rel]; linarith)).trans (x.anti hbc.le)

theorem w383440 (x : w560912 L) (a : ℝ) (S : L) :
    w530770 (v777704 S) x - a * val S ≤ w530770 (v777704 (x.step a)) x - a * val (x.step a) ∧
    (w530770 (v777704 (x.step a)) x - a * val (x.step a) ≤ w530770 (v777704 S) x - a * val S → S ≤ x.step a) := by
  simpa only [w744319, w489059, w328518, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    w881159 (x.v933416 (-a)) S

theorem w359561 {x y : w560912 L} (h : ∀ a, 0 ≤ w530770 (v777704 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.v008408 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).v008408 := by
  have w212942 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (w663959 x y) :=
    ((w811940 x y).sub (integrable_const c)).pos_part
  have w827357 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (w663959 x y) :=
    ((w495244 x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have w724603 : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (w663959 x y) :=
    (((w811940 x y).add (w495244 x y)).sub (integrable_const c)).pos_part
  rw [w773403, ← w687610 x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [w315221, ← integral_add w212942 w827357]
  refine integral_mono (w212942.add w827357) w724603 fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end w357961.w560912.w047084
