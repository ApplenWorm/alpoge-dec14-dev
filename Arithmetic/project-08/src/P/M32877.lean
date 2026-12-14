module
public import P.M80690
import P.M88774

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField w439130.w642147.Frame.v349236

private lemma w479527 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 := by
  have h : IsIntegral ℤ (n : F) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨(n : F), h⟩ : 𝓞 F)

theorem w204884 : w188921 := by
  intro F _ _ n hn
  have w143865 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hfin, hsum⟩ := w085044 F (n : F) w143865
  have heq : (fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))) =
      fun w => -Real.log (w (n : F)) := by
    funext w
    have hpos : 0 < w (n : F) := w.pos_iff.2 w143865
    rw [map_inv₀, max_eq_right ((one_le_inv₀ hpos).2 (w479527 w n)),
      Real.log_inv]
  have hsub : (Function.support fun w : FinitePlace F => -Real.log (w (n : F))) ⊆
      Function.support fun w : FinitePlace F => Real.log (w (n : F)) := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, neg_zero])
  rw [heq]
  refine ⟨hfin.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp),
    Finset.sum_neg_distrib]
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)] at hsum
  have hinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) =
      Module.finrank ℚ F * Real.log n := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end w387988.w897473
