import P.M25215
import P.M51574

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w823547

theorem w765149 (sl : w962545) (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1))
    (hU : U.w169128) : ∀ᶠ L in v094498 n,
    (U.v532100 L).w169128 ∧ (U.v532100 L).v957260 = U.v957260 ∧ (∀ f, U.w750543 f → (U.v532100 L).w750543 f) ∧
    (∀ f, U.w418478 f → (U.v532100 L).w418478 f) ∧ (∀ B, U.w026923 B → (U.v532100 L).w026923 B) ∧
    (∀ φ, U.w021741 φ → (U.v532100 L).w021741 φ) ∧ (U.v532100 L).Le U.α (U.v532100 L).α ∧ (U.v532100 L).Le (U.v532100 L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [v094498, eventually_pure, w468231]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [v094498, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, w624511, w886459, w407511, ⟨C, w215507⟩, ⟨C', w550863⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, w079641, w166225, w285968, w924829, _, ⟨D, w568345⟩, ⟨D', w180261⟩⟩
    rw [← w875706 X U a L]
    refine ⟨l1, w079641.trans s2, fun f h => w166225 f (w624511 f h), fun f h => w285968 f (w886459 f h), fun B h => w924829 B (w407511 B h),
      fun φ h => Submodule.span_mono (fun B hB => w924829 B (w407511 B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [w215507 x hx.1, w568345 x hx]
    · linarith [w550863 x hx.1, w180261 x hx]

end w823547

open w823547 in
theorem w479248 : w297224 := fun sl n =>
  ⟨w612587 n, w382697 n, w052900 n, w468231, w875706, w765149 sl n⟩

end w439130.w705092.v776857
