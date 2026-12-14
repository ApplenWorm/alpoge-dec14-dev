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
  simp [w501368, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (w501368 c) :=
  ⟨by rw [w420359, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem w388039 (c a : ℝ) :
    (w501368 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, w420359]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def w755921 (S : L) : w560912 L := (v777704 S).v933416 (-(1 / 2))

theorem w699432 (S : L) (a : ℝ) : (w755921 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [w755921, w328518, w340612]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem w193374 (S : L) : v804745 (w755921 S) (1 / 2) where
  low a ha := by rw [w699432, ite_eq_left ha]
  high a ha := by rw [w699432, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem w056157 (z : w560912 L) (S : L) : w530770 z (w755921 S) = w530770 z (v777704 S) - z.v463997 / 2 := by
  rw [w755921, w744319]; ring

theorem w170992 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    w911999 (w755921 S) (w755921 T) U := by
  rw [w911999, w056157, w056157, w229852, w229852, w489059, hS, hT]; ring

variable (hm : v296260 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem w793165 : (w755921 S).v463997 = 0 := by rw [w755921, w669734, w489059, hm, hS]; ring

theorem w386033 (hT : val T = 1 / 2) : w530770 (w755921 S) (w755921 T) = val (S ⊓ T) - 1 / 4 := by
  rw [w056157, w793165 hm hS, w044525, w056157, w229852, w489059, hT, inf_comm]; ring

theorem w905501 : w225675 (w755921 S) = 1 / 2 := by
  refine (sq_eq_sq₀ (w603083 _) (by norm_num)).1 ?_
  rw [← w206583, w386033 hm hS hS, inf_idem, hS]; norm_num

theorem w724036 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : w880964 (w755921 S) (w755921 T) :=
  w097547 (by rw [w905501 hm hS, w905501 hm hT])
    (by rw [w386033 hm hS hT, h, w694147.val_bot, w905501 hm hS]; norm_num)

theorem w124431 : (w755921 S).v008408 = w501368 (1 / 2) :=
  w556583 _ fun a => by
    rw [w388039, w699432]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← v296260, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, w694147.val_bot] <;> norm_num

omit hm hS

theorem w744668 {x : w560912 L} {r : ℝ} (hx : x.v008408 = w501368 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).v008408 = w501368 (c * r) :=
  w556583 _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [w927538 hc, ← w212221, hx, w388039, div_le_iff₀' pos, mul_neg]

theorem v804745.box {x y : w560912 L} {R R' : ℝ} (hx : v804745 x R) (hy : v804745 y R') : v804745 (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using w570824 x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (w139756 (z := const (R + R')) (fun b c => ?_) a).trans (w185575 ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [w747297 (by linarith)]
    exact le_top

theorem v804745.v470658 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) {x : w560912 L} {R : ℝ} (hx : v804745 x R) :
    v804745 (v470658 f w573381 ht x) R where
  low a ha := by rw [w040377, hx.low a ha, ht]
  high a ha := by rw [w040377, hx.high a ha, w309117 f w573381]

theorem w077344 (x : w560912 L) {a b : ℝ} (h : a ≤ b) : x.v008408.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, w212221, w212221]
end w357961.w080701.w711531
