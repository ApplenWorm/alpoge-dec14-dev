module
public import P.M05796
public import P.M59346

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private def w805943 : w.v001272 := ⟨∅, fun _ => v887503.o, fun q => (w.v485645 q).w464316⟩

private theorem w573743 (x : w.W.M.F) : w.w664959 (w805943 w) x = w.v319926 x := by
  simp [v166225.w664959, w805943]

theorem w178017.w533790 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.v090508 x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.w152852 y ∧ w510657 y δ (R + 2 * δ) ∧ w.v319926 y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.v463997| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, w850081⟩ := hy₀.v189190 hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, w850081⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold w510657
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem w178017.w567268 {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (w971534 : w.w152852 y)
    (w001209 : w.w152852 z) (hy : w510657 y δ S) (hz : w510657 z δ S) :
    w.v319926 (y ⊞₂ z) ≤ w.v319926 y + w.v319926 z + w.w809109 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (v921748 L), ∑ p ∈ s, w.w046855 p y z S * w.w866283 p ≤
        w.v319926 y + w.v319926 z + w.w809109 * S * Real.log (2 * S / δ)) ∧
      ∀ p : v921748 L, dist (w.w420401 p (y ⊞₂ z)) (w.w420401 p y ⊞₂ w.w420401 p z) ^ 2 ≤ 8 * S * w.w046855 p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have w451795 : ∀ s : Finset (v921748 L), w.v319926 (y ⊞₂ z) + ∑ p ∈ s, w.w866283 p * w.w046855 p y z S ≤
      w.v319926 y + w.v319926 z + w.w809109 * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.w949725.box y z δ S hδ hS w971534 w001209 hy hz (w805943 w) s (fun _ _ q hq => by simp [w805943] at hq)
    simpa only [w573743] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using w451795 ∅
  · have h0 := Ext.w488754 w.toExt (Ext.w939227 w.toExt w971534 w001209)
    have h1 := w451795 s
    have h2 : ∑ p ∈ s, w.w046855 p y z S * w.w866283 p = ∑ p ∈ s, w.w866283 p * w.w046855 p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := v166225.w648851 w.tov166225 p w971534 w001209 hS0
    have i := v166225.w934199 w.tov166225 p y z
    linarith

end w883580.Field.v690086
