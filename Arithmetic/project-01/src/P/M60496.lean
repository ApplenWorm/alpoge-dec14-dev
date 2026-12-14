module
public import P.M69504

@[expose] public section

noncomputable section

namespace w439130.w611278

open KaehlerDifferential

private def w691437 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma w211724 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (w691437 (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma w443572 {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (w691437 (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem w313423 : w320767 := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (w691437 x)
    (w443572 hB.1) (w211724 x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (w691437 x) hE.1 hE.2

end w439130.w611278
