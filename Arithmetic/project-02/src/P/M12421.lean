import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w971285

theorem v866057 (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'] :
    Nontrivial (TensorProduct k k' K) :=
  Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k k' K
    (algebraMap k k').injective (algebraMap k K).injective

end w971285

theorem w971285 : w400494 := by
  intro k K k' _ _ _ _ _
  have := w971285.v866057 k K k'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k k' K)
  let : Field (TensorProduct k k' K ⧸ m) := Ideal.Quotient.field m
  let f : K →+* TensorProduct k k' K ⧸ m := (Ideal.Quotient.mk m).comp
    (Algebra.TensorProduct.includeRight : K →ₐ[k] TensorProduct k k' K).toRingHom
  let : Algebra K (TensorProduct k k' K ⧸ m) := f.toAlgebra
  have hf : ∀ b : K, algebraMap K (TensorProduct k k' K ⧸ m) b =
      Ideal.Quotient.mk m (TensorProduct.tmul k (1 : k') b) := fun _ => rfl
  refine ⟨TensorProduct k k' K ⧸ m, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, inferInstance, ?_⟩
  · refine IsScalarTower.of_algebraMap_eq fun r => ?_
    rw [hf, ← Ideal.Quotient.mk_algebraMap]
    congr 1
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have h : Ideal.Quotient.mk m (TensorProduct.tmul k a b) =
          algebraMap k' (TensorProduct k k' K ⧸ m) a *
            algebraMap K (TensorProduct k k' K ⧸ m) b := by
        rw [hf, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
      rw [h]
      exact mul_mem (algebraMap_mem _ a) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

end w439130.w285463
