module

public import P.M82057
import P.M35835

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
open Classical in
def w868153 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : w702044 p) : w033884 (Ω.Sub Unit) :=
  if h : t = 0 then 1 else w287216 ((X.w110838 a).tor p D (Units.mk0 t h))⁻¹ * X.a (w519805 a u) *
    w287216 ((X.w110838 a).tor p D (Units.mk0 t h))
theorem w951076 (a : ℕ) (u : w617383 p m) (D : ℕ) : X.w868153 a u D 0 = 1 := dite_eq_left rfl
private theorem w327682 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) :
    X.w868153 a u D t = w287216 ((X.w110838 a).tor p D t)⁻¹ * X.a (w519805 a u) * w287216 ((X.w110838 a).tor p D t) := by
  rw [w868153, dite_eq_right t.ne_zero, Units.mk0_val]
theorem w055155 (a D : ℕ) (t : w702044 p) : X.w868153 a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.w951076 a 0 D
  · rw [w327682, w222168, map_one, mul_one, map_inv, inv_mul_cancel]
theorem w205080 (a : ℕ) (u u' : w617383 p m) (D : ℕ) (t : w702044 p) :
    X.w868153 a (u + u') D t = X.w868153 a u D t * X.w868153 a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [w951076, mul_one]
  · simp only [w327682, w030014, map_mul, map_inv w287216]
    group
theorem w256450 (a : ℕ) (u : w617383 p m) (D : ℕ) (r : (w702044 p)ˣ) (t : w702044 p) :
    w287216 ((X.w110838 a).tor p D r)⁻¹ * X.w868153 a u D t * w287216 ((X.w110838 a).tor p D r) = X.w868153 a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, w951076, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [w327682, map_mul, map_inv w287216]
    group
private theorem w056427 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) {N : w943200 p m} (h : w480725 N)
    (hN : w735106 (Finsupp.single a 1) N) :
    X.w868153 a u D t • X.ζ N = w287216 ((X.w110838 a).tor p D t)⁻¹ • X.ζ (v481252 (w519805 a u) N) := by
  rw [w327682, mul_smul, mul_smul, w364233.w003958 (n := X.w110838 a) (X.w834862 h hN), X.w217645 _ h]
theorem w600455 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : w702044 p) {N : w943200 p m} (h : w480725 N) (hN : N ≤ hyp 1 a) :
    X.w868153 a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [w951076, one_smul]
  · rw [X.w056427 a u D t h (w364233.w635908 hN), w364233.w547287 u hN]
    exact w364233.w190518 (X.w834862 h (w364233.w635908 hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem w553131 (D : ℕ) (t : (w702044 p)ˣ) : X.w868153 a (v663444 b) D t • X.ζ (w353116 i a b 0) = X.w871531 i a b 1 D t ∧
    (X.w868153 a (v663444 b) D t)⁻¹ • X.ζ (w353116 i a b 0) = X.w871531 i a b (-1) D t := by
  have key : ∀ q, X.w868153 a (q • v663444 b) D t • X.ζ (w353116 i a b 0) = X.w871531 i a b q D t := fun q => by
    rw [X.w056427 _ _ _ _ (.inl (w364233.w721190 _ _ _ _)) (w364233.w229434 _), w364233.w312066 h, zero_add, w871531]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← w205080, add_neg_cancel, w055155]
private theorem w104157 (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (w702044 p)ˣ) :
    X.w871531 i a b s D (t * r) = w287216 ((X.w110838 a).tor p D r)⁻¹ • X.w871531 i a b s D t := by
  simp only [w871531, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem w489467 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.w631435 (Finsupp.single a 1) (w353116 i a b s) := w364233.w489467 X h hs
theorem w504508 : X.w069849 i a b := w364233.w504508 X hi h
private theorem w115482 (s t r : ι → (w702044 p)ˣ) (hr : ∀ x, (s x : w702044 p) + t x = r x) :
    w249114 p (fun D x => ((X.w868153 a (v663444 b) D (t x))⁻¹ * X.w868153 a (v663444 b) D (r x) * (X.w868153 a (v663444 b) D (s x))⁻¹) •
      X.ζ (w353116 i a b 0)) fun _ _ => X.ζ (w353116 i a b 0) := by
  have one : ∀ x, ((s x / r x : (w702044 p)ˣ) : w702044 p) + (t x / r x : (w702044 p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.w504508 hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => w287216 ((X.w110838 a).tor p D (r x))⁻¹).smul fun D x => (X.w868153 a (v663444 b) D (t x))⁻¹
  refine (w249114.v712382 fun D x => ?_).trans (base.trans (.v712382 fun D x => ?_))
  · have e := X.w104157 (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.w553131 h D (s x)).2, e, X.w327682 a _ D (r x), mul_smul, mul_smul, map_inv w287216,
      smul_inv_smul]
  · rw [← w104157, div_mul_cancel, ← (X.w553131 h D (t x)).1, inv_smul_smul]
theorem w172020 (s t : ι → w702044 p) (hst : ∀ x, s x + t x ≠ 0) :
    w249114 p (fun D x => ((X.w868153 a (v663444 b) D (t x))⁻¹ * X.w868153 a (v663444 b) D (s x + t x) * (X.w868153 a (v663444 b) D (s x))⁻¹) •
      X.ζ (w353116 i a b 0)) fun _ _ => X.ζ (w353116 i a b 0) := by
  refine w249114.w932081 (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases w513829 : J
  · refine .v712382 fun D x => ?_
    rcases x.2.mpr w513829 with e | e <;> simp [e, w951076]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => w513829 (x.2.mp e)
    exact X.w115482 hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end w248723

end w357961.w560388
