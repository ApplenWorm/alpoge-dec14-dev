module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain

open scoped Classical in
private theorem w650649 {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    w698540 (Y.biUnion f) ≤ ∑ y ∈ Y, w698540 (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [w698540]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (w079263 _ _).trans (add_le_add le_rfl ih)

theorem w988863 : w276216 := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion w241348, ?_, fun v w573381 y hy hy0 ↦ ?_⟩
  · calc w698540 (Y.biUnion w241348)
        ≤ ∑ y ∈ Y, w698540 (w241348 y) := w650649 Y w241348
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (w790976 y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact w573381 (Finset.mem_biUnion.mpr ⟨y, hy, (w172054 hy0).mpr h⟩)

end w387988.w206840
