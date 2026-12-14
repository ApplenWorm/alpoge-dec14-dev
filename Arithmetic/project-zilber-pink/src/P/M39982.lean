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
theorem w951076 (a : ℕ) (u : w617383 p m) (D : ℕ) : X.w868153 a u D 0 = 1 := dif_pos rfl
private theorem w327682 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) :
    X.w868153 a u D t =
      w287216 ((X.w110838 a).tor p D t)⁻¹ * X.a (w519805 a u) * w287216 ((X.w110838 a).tor p D t) := by
  rw [w868153, dif_neg t.ne_zero, Units.mk0_val]
theorem w055155 (a D : ℕ) (t : w702044 p) : X.w868153 a 0 D t = 1 := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [w951076, w327682, w222168]
theorem w205080 (a : ℕ) (u u' : w617383 p m) (D : ℕ) (t : w702044 p) :
    X.w868153 a (u + u') D t = X.w868153 a u D t * X.w868153 a u' D t := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [w951076, w327682, w030014]
  group
theorem w256450 (a : ℕ) (u : w617383 p m) (D : ℕ) (r : (w702044 p)ˣ) (t : w702044 p) :
    w287216 ((X.w110838 a).tor p D r)⁻¹ * X.w868153 a u D t * w287216 ((X.w110838 a).tor p D r) =
      X.w868153 a u D (r * t) := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · simp [w951076]
  rw [← Units.val_mul, mul_comm r t, w327682, w327682]
  simp only [map_mul, mul_inv_rev, map_inv]
  group
private theorem w056427 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) {N : w943200 p m} (h : w480725 N)
    (hN : w735106 (Finsupp.single a 1) N) :
    X.w868153 a u D t • X.ζ N = w287216 ((X.w110838 a).tor p D t)⁻¹ • X.ζ (v481252 (w519805 a u) N) := by
  rw [w327682, mul_smul, mul_smul, w364233.w003958 (n := X.w110838 a) (X.w834862 h hN),
    X.w217645 _ h]
theorem w600455 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : w702044 p) {N : w943200 p m} (h : w480725 N)
    (hN : N ≤ hyp 1 a) : X.w868153 a u D t • X.ζ N = X.ζ N := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · rw [w951076, one_smul]
  have k := w364233.w635908 hN
  rw [X.w056427 a u D t h k, w364233.w547287 _ hN,
    w364233.w190518 (n := X.w110838 a) (X.w834862 h k)]

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem w553131 (D : ℕ) (t : (w702044 p)ˣ) :
    X.w868153 a (v663444 b) D t • X.ζ (w353116 i a b 0) = X.w871531 i a b 1 D t ∧
      (X.w868153 a (v663444 b) D t)⁻¹ • X.ζ (w353116 i a b 0) = X.w871531 i a b (-1) D t := by
  have e := X.w205080 a (v663444 b) (-v663444 b) D t
  rw [add_neg_cancel, w055155, eq_comm, mul_eq_one_iff_inv_eq] at e
  have f := w364233.w312066 (i := i) h (0 : ZMod (p ^ (m + 1)))
  have g := fun u => X.w056427 a u D t (.inl (w364233.w721190 i a b 0)) (w364233.w229434 _)
  rw [e, g, g, ← neg_one_smul (ZMod (p ^ (m + 1))), f, ← one_smul (ZMod (p ^ (m + 1))) (v663444 b), f,
    zero_add, zero_add]
  exact ⟨rfl, rfl⟩
private theorem w104157 (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (w702044 p)ˣ) :
    X.w871531 i a b s D (t * r) = w287216 ((X.w110838 a).tor p D r)⁻¹ • X.w871531 i a b s D t := by
  simp only [w871531, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem w489467 {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.w631435 (Finsupp.single a 1) (w353116 i a b s) :=
  w364233.w489467 X h hs
private theorem w115482 (s t r : ι → (w702044 p)ˣ) (hr : ∀ x, (s x : w702044 p) + t x = r x) :
    w249114 p (fun D x => ((X.w868153 a (v663444 b) D (t x))⁻¹ * X.w868153 a (v663444 b) D (r x) *
      (X.w868153 a (v663444 b) D (s x))⁻¹) • X.ζ (w353116 i a b 0)) fun _ _ => X.ζ (w353116 i a b 0) := by
  refine (w249114.v712382 fun D x => ?_).trans (((w249114.comp (w364233.w504508 X hi h)
    fun _ x => ⟨(s x * (r x)⁻¹, t x * (r x)⁻¹), by simp [← add_mul, hr]⟩).smul fun D x =>
      (X.w868153 a (v663444 b) D (t x))⁻¹ * w287216 ((X.w110838 a).tor p D (r x))⁻¹).trans
    (w249114.v712382 fun D x => ?_))
  · have e := X.w104157 (i := i) (a := a) (b := b) (-1) D (r x) (s x * (r x)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [mul_smul, mul_smul, (X.w553131 h D (s x)).2, e, X.w327682 a _ D (r x)]
    simp only [map_inv, mul_smul, smul_inv_smul]
  · dsimp only
    rw [mul_smul, ← X.w104157, inv_mul_cancel_right, ← (X.w553131 h D (t x)).1, inv_smul_smul]
theorem w172020 (s t : ι → w702044 p) (hst : ∀ x, s x + t x ≠ 0) :
    w249114 p (fun D x => ((X.w868153 a (v663444 b) D (t x))⁻¹ * X.w868153 a (v663444 b) D (s x + t x) *
      (X.w868153 a (v663444 b) D (s x))⁻¹) • X.ζ (w353116 i a b 0)) fun _ _ => X.ζ (w353116 i a b 0) := by
  refine w249114.w932081 (fun x => s x = 0 ∨ t x = 0) fun j => ?_
  by_cases hj : j
  · exact w249114.v712382 fun D x => by obtain e | e := x.2.mpr hj <;> simp [e, w951076]
  have n (x : {x // (s x = 0 ∨ t x = 0) = j}) := not_or.1 (hj ∘ x.2.mp)
  exact X.w115482 hi h (ι := {x // _ = j}) (fun x => .mk0 (s x) (n x).1)
    (fun x => .mk0 (t x) (n x).2) (fun x => .mk0 (s x + t x) (hst x)) fun _ => rfl
end w248723

end w357961.w560388
