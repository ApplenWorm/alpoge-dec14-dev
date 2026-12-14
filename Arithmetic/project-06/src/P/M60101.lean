module
public import P.M79652
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

private lemma w078916 (hL : w110534) {F : Type} [Field F] [NumberField F] (N : ℕ+) :
    (∀ w : w877358 F, 0 ≤ Real.log (w.bound N)) ∧ (Function.support fun w : w877358 F => Real.log (w.bound N)).Finite ∧
      ∑ᶠ w : w877358 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  obtain ⟨-, h2, h3, h4, -⟩ := hL F
  refine ⟨fun w => Real.log_nonneg (h2 w N N).1, ?_, h4 N⟩
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  refine (h3 _ hN).1.subset fun w hw => ?_
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hw ⊢
  intro h1
  apply hw
  simp [w877358.bound, h1]

theorem w180516 (hL : w110534) {F : Type} [Field F] [NumberField F] (N : ℕ+) (T : Finset (w877358 F)) :
    ∑ w ∈ T, Real.log (w.bound N) ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨h0, hfin, hsum⟩ := w078916 hL (F := F) N
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := T ∪ hfin.toFinset) (fun w hw => by
    rw [Finset.mem_coe, Finset.mem_union]; exact Or.inr (hfin.mem_toFinset.mpr hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem w522014 (hL : w110534) {F : Type} [Field F] [NumberField F] (N : ℕ+) (l f : w877358 F → ℝ)
    (hf : f.support.Finite) (h : ∀ w, |l w - f w| ≤ Real.log (w.bound N)) :
    l.support.Finite ∧ |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, hfin, hsum⟩ := w078916 hL (F := F) N
  have hS := hf.union hfin
  have hl : l.support ⊆ f.support ∪ Function.support fun w : w877358 F => Real.log (w.bound N) := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    have hw' := h w
    rw [hc.1, hc.2, sub_zero] at hw'
    exact hw (abs_nonpos_iff.mp hw')
  refine ⟨hS.subset hl, ?_⟩
  rw [← hsum, finsum_eq_sum_of_support_subset l (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact hl),
    finsum_eq_sum_of_support_subset f (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right),
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => h w)

end w439130.v875870.w066109
