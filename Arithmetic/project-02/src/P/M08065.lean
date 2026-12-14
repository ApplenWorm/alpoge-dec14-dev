import P.M70914
import P.M13587
import P.M32480

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w087414 : w065274 := by
  intro k V V' _ _ _ _ _ U'
  refine ⟨fun I U s hs h => ?_, fun U => ?_⟩
  · obtain ⟨r, u, q, -, hq, -, w087246, rfl⟩ := w902839 k V V' ⊤ U' s hs
    obtain ⟨g, -, hg⟩ := w969705 hq
    refine Submodule.sum_mem _ fun l _ => w343672 ((Submodule.mem_iInf _).2 fun p => ?_) (w087246 l)
    have := w866021 (p := fun s => TensorProduct.rid k V ((g l).lTensor V s) ∈ U p)
      (fun u hu q _ => by simpa using (U p).smul_mem _ hu) (fun s t h1 h2 => by simpa using add_mem h1 h2) (h p)
    simpa [hg] using this
  · have e := LinearEquiv.ofInjective (TensorProduct.mapIncl U U')
      (Module.Flat.tensorProduct_mapIncl_injective_of_right U U')
    rw [show LinearMap.range (TensorProduct.mapIncl U U') = box U U' from TensorProduct.range_mapIncl U U'] at e
    exact ⟨by rw [← e.finrank_eq, finrank_tensorProduct], fun _ _ => Module.Finite.equiv e⟩

end w439130.w902588.v878938
