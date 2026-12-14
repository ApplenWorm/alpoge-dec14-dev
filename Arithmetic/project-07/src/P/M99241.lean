module
public import P.M51548

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221

open Classical in
private theorem w287825 (X : w289150) {τ : Type} [Fintype τ] (S : v750023 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ w799342 X S a := by
  push Not at h
  simp [w799342, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem w255144 (X : w289150) {τ : Type} [Fintype τ] (S : v750023 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ w799342 X S a := by
  simp [w799342, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def w768146 (X : w289150) {τ : Type} [Fintype τ] (S : v750023 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → w799342 X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, w287825 X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, w255144 X S a t ht⟩

private theorem w478030 (X : w289150) {τ : Type} [Fintype τ] (S : v750023 (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (w768146 X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [w768146] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem w935119 : w105980 := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (w768146 X S a) (w478030 X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ w799342 X S a := by
        intro hm
        simp only [w799342, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [w190533, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, w289150.y, sub_eq_zero] at h0
      simpa [w263211, w729816, w768146, h, w289150.y] using h0
    · simp [w263211, w729816, w768146, h]
  · simp [w263211, w282623, w768146, w289150.y]
  · simp [w263211, w282623, w768146]

end w439130.v262029.w374723.w838338
