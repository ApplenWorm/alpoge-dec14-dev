import P.M02337
import P.M83647
set_option autoImplicit false

namespace w341306.w776185
open Filter
theorem w339300 : v602443 → v878938 → w721673 → v611333 → w353862 := by
  intro w727006 w500014 w819849 cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := w500014 n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, w573381, e⟩ := fin k u
    obtain ⟨f, w085608, hf⟩ := w031424.w225675 (μ := μ) (m := M.m) (m' := M.m') M.w818296 (fun g h => ((w727006 n S M).mm g h).2.1) p q v fun i j => w031424.v908891 fun α β =>
      ⟨(hμ α β).1, by rw [w819849 n S M α β _ _ (w573381 j) (w573381 i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact w031424.v202846 w085608 hf le
  simpa using this
end w341306.w776185
