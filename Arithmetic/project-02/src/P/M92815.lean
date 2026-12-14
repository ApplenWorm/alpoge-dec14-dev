import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w941891 : w953909 := by
  rintro hT k V V' _ _ _ _ _ b ν ν' _ _ ⟨r, e, rfl, h⟩ ⟨r', e', rfl, h'⟩
  obtain ⟨on, sp⟩ := hT k V V' b ν ν' r r' e e' h h'
  refine ⟨⟨_, _, sp, on⟩, fun s hs h1 => ?_, fun v w573381 v' hv' => ?_⟩
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.ge hs)
    refine sum_mem fun p _ => ?_
    rw [smul_tmul']
    exact w083360 ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
      (w122085 h _ _).trans_le ((w927731 on a p).trans h1)⟩ ⟨Submodule.subset_span ⟨_, rfl⟩, (w843165 h' _).le⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 w573381
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv'
    have := on fun p => x (finProdFinEquiv.symm p).1 * x' (finProdFinEquiv.symm p).2
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => (x p.1 * x' p.2) • e p.1 ⊗ₜ[k] e' p.2,
      Fintype.sum_prod_type] at this
    simp only [← smul_tmul_smul, ← tmul_sum, ← sum_tmul] at this
    rw [this]
    exact Finset.sup_le fun p _ => by rw [map_mul]; exact mul_le_mul' (w927731 h x _) (w927731 h' x' _)

end w439130.w902588.v878938
