module
public import P.M74183

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w993584.w657994
open w357961 w357961.w080701

theorem w155375 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, w131897 → Γ γ) (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : w369767 (v908891 (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := w063112.w523873 hX e
  exact w063112.w812984 (E' := fun o => (e fun γ => X γ o).2) h

end w883580.Field.v690086.w993584.w657994
