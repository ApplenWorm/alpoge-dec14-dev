module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w458448

private theorem w910200 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem w196601 {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (w063846 : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, w063846 i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * w063846 i x + v x := by
  classical
  choose Dc w058356 using fun i : Fin m => w671996.v682046 (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose w063846 w378312 using fun i => w671996.w924966 (K := K) (Dc i)
  set w109557 : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • w063846 i with hD0
  have w690846 : ∀ j, w109557.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, w910200, w378312, w058356]
  have w284061 : ∀ f, w109557 (algebraMap C K f) = 0 := fun f => by
    have := w671996.w715105 (w109557.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact w690846 j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, w573381⟩ := w671996.w141057 w109557 w284061
  refine ⟨Dc, w063846, v, w378312, fun x => ?_⟩
  rw [w573381, hD0]
  simp [Derivation.coe_sub, w910200, smul_eq_mul]

end w387988.w430892.w458448
