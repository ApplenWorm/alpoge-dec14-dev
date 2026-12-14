module

public import P.M48127
public import P.M16947
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

def w938532 (x y : w560912 L) : ℝ := ∫ p, p.1 * p.2 ∂w663959 x y

private theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
  (w317781 x y).integrable one_le_two

private theorem v154376 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y) :=
  (w317781 x y).integrable_mul (w039952 x y)

theorem w151279 (z x : w560912 L) {U : Set ℝ} (hU : IsUpperSet U) :
    w938532 z (v777704 (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂w663959 z x := by
  have law := w658064 _ _ w434915 (w875107 hU) z x
  rw [v637671] at law
  have w766448 : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((w875107 hU).mono.measurable.comp measurable_snd)
  rw [w938532, w057889 x hU, law, integral_map w766448.aemeasurable (by fun_prop)]
  rfl

theorem w103040 (z x : w560912 L) (a : ℝ) :
    w938532 z (v777704 (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂w663959 z x := by
  rw [← w276239, w151279 z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem w264460 (z x : w560912 L) : w938532 z (v777704 ⊤) = ∫ p, p.1 ∂w663959 z x := by
  simpa [x.top] using w151279 z x isUpperSet_univ

theorem w939796 (z x : w560912 L) : w938532 z x = w615686 (fun S => w938532 z (v777704 S)) x := by
  simp only [w615686, w103040, w264460 z x]
  rw [w626992 (w527455 measurable_snd measurable_fst (w811940 z x) (v154376 z x)),
    w889422 measurable_snd measurable_fst (w811940 z x) (v154376 z x), w938532]

private theorem w725411 (z : w560912 L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂w663959 z (v777704 S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂w663959 z (v777704 S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (v777704 S).step 1 = S := w429276 S one_pos le_rfl
  congr 1
  · rw [← one, ← w076839, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← w509481 z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem w491182 (z : w560912 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      w938532 z (v777704 S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have w766448 : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (w663959 z (v777704 S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have w318804 : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (w663959 z (v777704 S)) :=
    ((w811940 z (v777704 S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← w725411]
  refine ⟨w527455 measurable_fst w766448 int w318804, ?_⟩
  rw [w889422 measurable_fst w766448 int w318804]
  simpa only [w429276 S one_pos le_rfl, mul_comm] using w103040 z (v777704 S) 1

theorem w860565 (z : w560912 L) : w938532 z (v777704 ⊥) = 0 := by
  simp [(w491182 z ⊥).2, w694147.val_bot]

theorem w628354 (z : w560912 L) (S T : L) :
    w938532 z (v777704 S) + w938532 z (v777704 T) ≤ w938532 z (v777704 (S ⊔ T)) + w938532 z (v777704 (S ⊓ T)) := by
  simp only [(w491182 z _).2]
  rw [← integral_add (w491182 z _).1 (w491182 z _).1,
    ← integral_add (w491182 z _).1 (w491182 z _).1]
  refine integral_mono ((w491182 z _).1.add (w491182 z _).1)
    ((w491182 z _).1.add (w491182 z _).1) fun a => ?_
  have h₁ := w919496.w982858 (z.step a) S T
  have h₂ := w919496.w391512 S T
  dsimp only
  split_ifs <;> linarith

theorem w298352 (z : w560912 L) {x y : w560912 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    w938532 z x + w938532 z y ≤ w938532 z (v078602 x y) := by
  rw [w939796 z x, w939796 z y, w939796 z (v078602 x y)]
  exact w577358 _ ⊤ (w860565 z) (fun S _ T _ => w628354 z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end w357961.w560912.w575358
