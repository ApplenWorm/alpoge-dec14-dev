import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w249069 : w031468 := by
  intro w265480 K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := w265480.w482450
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.w581873 _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, v861911.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [w289150.w393737, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (w183966 cl).2 fun P =>
      P.w826404 (le_of_eq (by simp; ring)) (P.w058150 cl.w633397 ((w183966 cl).1 hq P) ((w183966 cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [v861911.ν, v861911.ν, v861911.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [w289150.w393737, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.w393737 C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.w393737 C.X n' i q') hi)

end w439130.w902588.w880667
