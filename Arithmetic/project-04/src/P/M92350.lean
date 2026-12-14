import P.M86023

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w187047

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X (n + 1)} {a : v506607 (n + 1)}

theorem w675231 (sh : w742713) (hU : U.w169128) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.w750543 f) :
    (U.slice a).w750543 f := by
  refine ((sh n X _ (w119896 sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (w475707 U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := w334082 sh hU hxU
  refine ⟨_, _, w435333 U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (w052072 a).differentiableOn fun _ hz => hz

theorem w797972 (sh : w742713) (hU : U.w169128) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.w418478 f) :
    (U.slice a).w418478 f := by
  obtain ⟨b, C, hC, h⟩ := (w822464 hf).exists
  obtain ⟨K, hK, hle⟩ := w855471 a
  refine w978597 (w675231 sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (w475707 U a x).1 hx
  rw [w328206, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (w754003 _).le

theorem w150590 (sh : w742713) (hU : U.w169128) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.w026923 B) :
    (U.slice a).w026923 B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => w797972 sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem w304286 : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := w855471 a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((w475707 U a x).1 hx).2] at this
  rw [w166840.α, w166840.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (w754003 _).ne']
  exact Real.log_le_log (w754003 _) this

omit [TopologicalSpace X] in
theorem w445469 : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := w607638 a ((U.slice a).p x)
  rw [((w475707 U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (w754003 _) (by linarith)

end w187047

end w439130.w705092.v776857
