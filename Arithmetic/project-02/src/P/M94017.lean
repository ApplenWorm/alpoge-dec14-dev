import P.M88854

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w779101 : w661221 := by
  intro w723876 w613781 k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm w156263
  obtain ⟨p1, p2, -⟩ := w613781 k K X s b hb L w M Q r f hw hf hQ hm
  refine ⟨?_, fun σ f' h1 h2 => ?_⟩
  · obtain ⟨σ, hσ⟩ := (w723876 k _ r _).1.mp (p1 w156263.1)
    refine ⟨σ, _, v359387.mul w156263 (c := ((w479701 Q f).submatrix id σ)⁻¹) ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hσ
    · rw [(p2 r _).1]
      exact Matrix.nonsing_inv_mul _ hσ.isUnit
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (w156263.2 ▸ v359387.v509008 h1 i)
    have h3 : w479701 Q f' = Matrix.of g * w479701 Q f := by
      rw [← (p2 r _).1]
      exact congrArg _ (funext fun i => (hg i).symm)
    have h4 : Matrix.of g * (w479701 Q f).submatrix id σ = 1 := by
      rw [← h2, h3]
      rfl
    have h5 := mul_eq_one_comm.mp h4
    have w911673 := (Matrix.isUnit_det_of_left_inverse h4).ne_zero
    refine ⟨w911673, by rw [h3, ← Matrix.mul_assoc, h5, Matrix.one_mul], fun T hT i j => ?_⟩
    let A : Matrix (Fin r) (Fin r) T := .of fun i j => ⟨w479701 Q f i (σ j), hT _ _⟩
    have hA : T.subtype.mapMatrix A = (w479701 Q f).submatrix id σ := rfl
    have h7 : A.det ≠ 0 := fun h => w911673 (by rw [← hA, ← RingHom.map_det, h, map_zero])
    have w376869 : Matrix.of g = T.subtype.mapMatrix A⁻¹ := by
      rw [← mul_one (T.subtype.mapMatrix A⁻¹), ← h5, ← mul_assoc, ← hA, ← map_mul, Matrix.nonsing_inv_mul _ h7.isUnit,
        map_one, one_mul]
    rw [h3, w376869, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (A⁻¹ i l).2 (hT _ _)

end w439130.w893729.v999155
