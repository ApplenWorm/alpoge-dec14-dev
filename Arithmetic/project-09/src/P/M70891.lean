module
public import P.M51548
public import P.M08835
public import P.M60071

@[expose] public section

namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221
open w439130.v262029.w374723.Field.v386368 w439130.v262029.w374723.Field.v386368.w371261
open Fintype (card)

private theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem w958761 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [w557432 z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have w573381 : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (w557432 z (hw i)).symm
  rw [w573381] at hφ
  exact hφ

private theorem w785491 {ι K F : Type} [Field K] [Field F] (z : v294081 K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : w440010 w t := by
  intro f hf
  have hz := (w958761 z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [w557432 z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem w237474 : w797885 := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS w552858 hT ha w107972 hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have w448513 : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact w107972 _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have w559697 : (Sum.inl j : S.γ ⊕ τ) ∉ w799342 X S a := by simp [w799342, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ w559697
    simp only [w190533, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have w559697 : (Sum.inr s : S.γ ⊕ τ) ∉ w799342 X S a := by simp [w799342, hi]
      have h := heq _ w559697
      simp only [w190533, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : w991101 S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (w785491 z' _ _ fun j => hx' (.inl j)) hH w552858.1
  have w513829 : w991101 (w622015 Empty S) (w929308 (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    w669321 (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) w552858
  have w579418 : ∀ i ∉ w622015 Empty S, aeval W (w929308 (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [w929308, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [w622015, h])
    · simp only [w929308, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [w622015, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have w565702 := etale _ K' ℚ (w622015 Empty S) (w929308 (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (w785491 z' W _ w448513) w579418 w513829
  have hsize : ∀ i, w854558 (G (3 * g)) (w263211 X S x') (W i) := fun i =>
    w013045 (Equiv.ofBijective _ (w462950 Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (w622015 Empty S) (w929308 (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => w586498 (by omega) (w909788 (fun k => k.elim) hS i)) w565702 i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => w586498 (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end w439130.v262029.w374723.w838338
