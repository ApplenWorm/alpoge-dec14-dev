import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w279307 : w817653 := by
  intro _ w143018 w498103 w647901 w883164 M Γ Γ'
  by_contra w713276
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := w647901 M Γ t ht
  obtain ⟨Z'⟩ := w647901 M Γ' t ht
  have h1 := (w883164 M Γ t Z ht).1
  have h2 := (w883164 M Γ' t Z' ht).1
  let w985299 : (Z.S ⊕ Z'.S) → w233111 M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let w553413 : ∀ i, ValuationSubring (w985299 i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (w985299 i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let w589363 : ∀ i, (w985299 i).V := fun i =>
    Sum.rec (motive := fun i => (w985299 i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have w732136 : ∀ i, w214054 (w985299 i) (w553413 i) (Af i) ∧ w148481 t (Af i) (w589363 i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((w143018 M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) w713276
    · exact absurd ((w143018 M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm w713276
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := w498103 M (Z.S ⊕ Z'.S) w985299 w553413 Af t (fun i => (w732136 i).1) hinj ht w589363
    (fun i => (w732136 i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, w479348 M.v760515 (w553413 (Sum.inl q)) ((w985299 (Sum.inl q)).ρ (w589363 (Sum.inl q))))
      = ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => w479348 M.v760515 Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, w479348 M.v760515 (w553413 (Sum.inr q)) ((w985299 (Sum.inr q)).ρ (w589363 (Sum.inr q))))
      = ∑ Q ∈ Z'.S, w479348 M.v760515 Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => w479348 M.v760515 Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end w439130.w285463
