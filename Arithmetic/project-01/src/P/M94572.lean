import P.M18148
import P.M37675

open MvPolynomial

namespace w675311

theorem w879181 : v119115 → w112353 := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y b r _ g w586492
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, r.gen.symm⟩)
  refine ⟨w874813.v749107 w586492, fun U Φ s w m => ?_⟩
  obtain ⟨Δ, d0, t, e⟩ := w874813.v375454 b.basis w586492
  refine ((w874813.w236555 d0 w).and_eventually (Filter.eventually_mem_set.2 (s.1.mem_nhds m))).mono fun w' q z => q.1 ?_
  have e' := (comp_aeval_apply τ (Φ w') Δ).symm.trans (congrArg (Φ w') e)
  rwa [map_mul, z, zero_mul, _root_.funext (s.2.2 w' q.2)] at e'

end w675311
