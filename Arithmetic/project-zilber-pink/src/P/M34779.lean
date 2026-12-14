module
public import P.M52273
public import P.M05796
public import P.M91936
public import P.M45441
import P.M88122
import P.M65838
import P.M11882

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w662189 (ν : h.v001272) (y : h.W.M.F) : h.w664959 ν y = h.v319926 y - w228578 ν y := rfl

theorem w145007 (y : h.W.M.F) : h.v319926 y.w219048 = h.v319926 y := by
  have e := h.w315560 1 (-y.v463997) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [w560912.w219048]
  exact e

private theorem w218808 : v296260 (h.W.M.Sub Unit) = 1 := by
  rw [w322504.w948958]
  exact h.W.mass

private theorem w788667 (p : v921748 L) : 0 ≤ h.w866283 p := by
  unfold Ext.w866283
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem w941473 (ν : h.v001272) (y : h.W.M.F) : w228578 ν y.w219048 = w228578 ν y := by
  unfold w228578
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.v485645 p).w110835 1 (-y.v463997) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [w560912.w219048, e]

variable (h) in
theorem w969120 (ν : h.v001272) (y : h.W.M.F) : h.w664959 ν y.w219048 = h.w664959 ν y := by
  rw [w662189, w662189, w145007, w941473]

theorem w874321 (ν : h.v001272) : 0 ≤ h.w606687 ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (w788667 h p) dist_nonneg

theorem w799140 (ν : h.v001272) (y y' : h.W.M.F) :
    |w228578 ν y - w228578 ν y'| ≤ dist y y' * h.w606687 ν := by
  unfold w228578 v166225.w606687
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.w866283 p := w788667 h p
  have key := ((h.v485645 p).w453492 y y').2.2.2.2 (ν.n p) v887503.o (ν.w907786 p) (h.v485645 p).w464316
  simp only [(h.v485645 p).w206923, sub_zero] at key
  have hc : dist y.w219048 y'.w219048 ≤ dist y y' := w560912.w473092 (w218808 h) y y'
  calc |h.w866283 p * (h.v485645 p).b y (ν.n p) - h.w866283 p * (h.v485645 p).b y' (ν.n p)|
      = h.w866283 p * |(h.v485645 p).b y (ν.n p) - (h.v485645 p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.w866283 p * (dist y y' * dist (ν.n p) v887503.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.w866283 p * dist (ν.n p) v887503.o) := by ring

theorem w986819 (y : h.W.M.F) : dist y.w219048 y = |y.v463997| := by
  rw [dist_comm]
  exact w075803.w352097.w979750 (w218808 h) y

theorem w586851 {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (w381257 s p).v463997 = ∑ i ∈ s, (p i).v463997 := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem w384365 (p : v921748 L) (n : (h.v485645 p).T.tow738040.X) : (h.v485645 p).b 0 n = 0 := by
  have e := (h.v485645 p).w110835 0 0 (0 : h.W.M.F) n
  rw [w903466.v171606, w560912.w352774, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem w713359 (ν : h.v001272) : h.w664959 ν 0 = 0 := by
  rw [w662189, h.w973360]
  simp [w228578, w384365]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w230864 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.v090508 x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.w152852 q ∧ w510657 q δ (R + 2) ∧ w.v319926 q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.v463997| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, w850081⟩ := hy.v189190 hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], w850081⟩

theorem w145776 {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.w152852 q ∧ w510657 q δ (R + 2)) →
      w.w152852 (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → w510657 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.v001272, w.w664959 ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.w664959 ν)).sum + l.length * (w.w809109 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.v665726.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [w713359]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have w578794 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.w809109 := by linarith [w.w949725.hundred]
    have hK : 0 ≤ w.w809109 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, w360789, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have w861575 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.w939227 hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := w510657.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.w949725.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (w510657.mono' hx.2 w578794)
          (w510657.mono' hm w861575) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end w883580.Field.v690086
