module
public import P.M46962

@[expose] public section

namespace w439130.w250134.w453766

open NumberField

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem w613020.v558892 (N : w613020 K E) (w : InfinitePlace K) :
    N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private theorem w613020.v479103 (N : w613020 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s ((-1 : K) • s)
  rw [N.smul, show s + (-1 : K) • s = 0 by simp, w613020.v558892] at h
  have hw : w (-1 : K) = 1 := by
    rw [← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  rw [hw, one_mul] at h
  linarith

theorem w483723 : w337016 := by
  intro K _ _ E _ _ _ _ N M Q f lam hQ hf hfl w159613 s hs w827350 t
  obtain ⟨q, w094685, w071167, α, hα⟩ := hQ t
  have w755455 : (q : 𝓞 K) • s - α • f ∈ M := M.sub_mem (M.smul_mem _ hs) (M.smul_mem _ hf)
  have hxK : (q : 𝓞 K) • s - α • f = (q : K) • s - (α : K) • f := by
    rw [← algebraMap_smul K (q : 𝓞 K) s, ← algebraMap_smul K α f, map_natCast]
  have hx0 : (q : 𝓞 K) • s - α • f ≠ 0 := by
    intro h0
    rw [hxK, sub_eq_zero] at h0
    have hq : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine w827350 (Submodule.mem_span_singleton.mpr ⟨(q : K)⁻¹ * α, ?_⟩)
    rw [mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨w, hw⟩ := w159613 _ w755455 hx0
  refine ⟨w, ?_⟩
  have hsplit : (q : 𝓞 K) • s - α • f =
      (q : K) • (s - t w • f) + ((q : K) * t w - α) • f := by
    rw [hxK, smul_sub, sub_smul, smul_smul]
    abel
  have w772288 : (q : ℝ) ≤ Q := by exact_mod_cast w071167
  have hbound : N.toFun w ((q : 𝓞 K) • s - α • f) ≤
      q * N.toFun w (s - t w • f) + 1 / 4 * lam := by
    rw [hsplit]
    refine (N.add_le _ _ _).trans ?_
    rw [N.smul, N.smul, InfinitePlace.map_natCast]
    gcongr
    · exact w613020.v479103 N w f
    · exact hα w
    · exact hfl w
  have hd := w613020.v479103 N w (s - t w • f)
  nlinarith

end w439130.w250134.w453766
