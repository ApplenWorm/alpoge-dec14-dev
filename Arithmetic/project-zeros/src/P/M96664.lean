module
public import P.M77897
public import P.M48627
public import P.M81629

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w080701.w711531
open w903466 w560912
variable {L : Type*} [w694147 L]

def w501368 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem w420359 (c : ℝ) (s : Set ℝ) : w501368 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [w501368, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (w501368 c) :=
  ⟨by simp only [w420359, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem w388039 (c a : ℝ) :
    (w501368 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, w420359, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def w755921 (S : L) : w560912 L := (v777704 S).v933416 (-(1 / 2))

theorem w699432 (S : L) (a : ℝ) : (w755921 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [w755921, w328518, w340612]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem w193374 (S : L) : v804745 (w755921 S) (1 / 2) :=
  ⟨fun a ha => by rw [w699432, ite_eq_left ha],
    fun a ha => by rw [w699432, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem w056157 (z : w560912 L) (S : L) : w530770 z (w755921 S) = w530770 z (v777704 S) - z.v463997 / 2 := by
  rw [w755921, w744319]; ring

theorem w170992 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    w911999 (w755921 S) (w755921 T) U := by
  show w530770 (v777704 U) (w755921 S) + w530770 (v777704 U) (w755921 T) = 0
  rw [w056157, w056157, w229852, w229852, w489059, hS, hT]; ring

variable (hm : v296260 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem w793165 : (w755921 S).v463997 = 0 := by
  rw [w755921, w669734, w489059, hS, hm]; norm_num

theorem w386033 (hT : val T = 1 / 2) : w530770 (w755921 S) (w755921 T) = val (S ⊓ T) - 1 / 4 := by
  rw [w056157, w793165 hm hS, w755921, w129695, w229852, w489059, hT]; ring

theorem w905501 : w225675 (w755921 S) = 1 / 2 := by
  have h := w386033 hm hS hS
  have h0 : 0 ≤ w225675 (w755921 S) := dist_nonneg
  rw [w206583, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem w724036 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : w880964 (w755921 S) (w755921 T) := by
  show w755921 S ⊞₂ w755921 T = 0
  refine w097547 (by rw [w905501 hm hT, w905501 hm hS]) ?_
  rw [w386033 hm hS hT, h, w694147.val_bot, w905501 hm hS]; norm_num

theorem w124431 : (w755921 S).v008408 = w501368 (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, w212221, w388039, w699432]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, w694147.val_bot]

omit hm hS

theorem w744668 {x : w560912 L} {r : ℝ} (hx : x.v008408 = w501368 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).v008408 = w501368 (c * r) := by
  rw [w946504, hx, w501368, w501368, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem v804745.box {x y : w560912 L} {R R' : ℝ} (hx : v804745 x R) (hy : v804745 y R') : v804745 (x ⊞₂ y) (R + R') := by
  rw [w075250] at hx hy ⊢
  have key (s t : ℝ) : (const s : w560912 L) ⊞₂ const t = const (s + t) := by
    rw [w618397]; ext a; simp only [w328518, w683294, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := w570544 hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := w570544 hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem v804745.v470658 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) {x : w560912 L} {R : ℝ} (hx : v804745 x R) :
    v804745 (v470658 f w573381 ht x) R :=
  ⟨fun a ha => by rw [w040377, hx.low a ha, ht],
    fun a ha => by rw [w040377, hx.high a ha, w309117 f w573381]⟩

theorem w077344 (x : w560912 L) {a b : ℝ} (h : a ≤ b) : x.v008408.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, w212221, w212221]
end w357961.w080701.w711531
