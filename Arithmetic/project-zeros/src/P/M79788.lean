module
public import P.M18644
public import P.M92575
public import P.M38897

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w047857.w525703

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w849279 (N : w816164 Ω) : N.w746031 0 := (N.w224517.w584887 0).2 (by simp)

theorem w096304 {N : w816164 Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.v286093 p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.v286093 p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using w816164.v286093.w574338 (N := N) (p := p) (D := D) (w849279 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [w560912.w927538 ha, w560912.w927538 ha, e]
    exact h1

theorem w942820 {N : w816164 Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : w509634 N p y) (a : ℝ≥0) :
    w509634 N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => w096304 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem w043292 (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → w617383 p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    w509634 (X.v945348 k) p fun _ (_ : Unit) => w381257 Finset.univ fun i => a i • X.ζ (v642264 (w i) (j i)) := by
  have hi : ∀ i, w509634 (X.v945348 k) p fun _ (_ : Unit) => a i • X.ζ (v642264 (w i) (j i)) := fun i =>
    w942820 (w823370.w598833 X k (w i) (j i)) (a i)
  unfold w381257
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact w509634.w574338 fun _ _ => w849279 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end w920300.w047857.w525703
