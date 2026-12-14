import P.M97857
import P.M89388

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w693740 (hp : v010040.w110534) (Z : Finset w687479) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E w687479) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, w231743 E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem w064905 {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem w180370 (hp : v010040.w110534) {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E) {c : w687479}
    (hc : w231743 E c) : v869863 T (fun v => Real.log (max 1 (v c))) ∧
      T.v333875 (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [v869863] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem w289224 : w145673 := by
  intro hp w592866 κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, w512847⟩ := w693740 hp (Finset.univ.image a)
  have hi (t) : w231743 E (a t) := w512847 _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := w592866 E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : v869863 T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨w747348, w583709⟩ := s2 κ _ fun t => (w180370 hp T (hi t)).1
  have := (s1 _ _ a1 w747348).2.2 0 (fun v => by simpa using w064905 _) fun v => w064905 _
  rw [a2, w583709, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (w180370 hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end w439130.w893729.v999155
