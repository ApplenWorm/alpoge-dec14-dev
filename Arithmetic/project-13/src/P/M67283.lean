import P.M94441
import P.M67268

open MeasureTheory
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

theorem w470319 : w167255 := by
  intro σ _ _ q _ Z E E' p p' hE w745764 hpp α
  have h1 : w080701.Loc (E α) := w080701.Loc.comp hE.1.1 (fun v => v α)
  have h2 : w080701.Loc (E' α) := w080701.Loc.comp w745764.1.1 (fun v => v α)
  have hloc : w080701.Loc (fun ω => E α ω - E' α ω) := (h1.v908891 h2).comp (fun x => x.1 - x.2)
  have w176568 := w080701.w304879 hloc 0
  rw [ZMod.card] at w176568
  set r := w080701.v780494 (fun ω => E α ω - E' α ω ≠ 0) with w125413
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ w080701.w682678.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ w080701.v780494 (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          w080701.v780494 (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 w745764.2
  have w427748 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have w463900 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr w463900
  linarith

end w439130.E.v973332
