module
public import P.M62425

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField InfinitePlace Module

namespace w862530

theorem w097252 (K : Type*) [Field K] [NumberField K]
    (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w = ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)
    (fun σ => g (InfinitePlace.mk σ))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  exact_mod_cast (card_filter_mk_eq w).symm

theorem w264508 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (τ : K →+* ℂ) [DecidableEq (K →+* ℂ)] [Fintype (L →+* ℂ)] :
    (Finset.univ.filter fun σ : L →+* ℂ => σ.comp (algebraMap K L) = τ).card = finrank K L := by
  let : Algebra K ℂ := τ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Finset.card_univ]
  symm
  refine Finset.card_nbij (fun f => (f : L →+* ℂ)) (fun f _ => ?_)
    AlgHom.coe_ringHom_injective.injOn (fun σ hσ => ?_)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun x => ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  · have hσ' : σ.comp (algebraMap K L) = τ := (Finset.mem_filter.1 hσ).2
    refine ⟨⟨σ, fun x => ?_⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    rw [RingHom.algebraMap_toAlgebra, ← hσ']
    rfl

end w862530

open w862530 in
theorem w218193 : w862530 := by
  intro F _ _ E φ
  classical
  rw [w097252 F (fun v => φ (v.comap (algebraMap E F))),
    w097252 E φ, Finset.mul_sum]
  simp_rw [comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun σ : F →+* ℂ => σ.comp (algebraMap E F))
    (fun σ => φ (InfinitePlace.mk (σ.comp (algebraMap E F))))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  exact_mod_cast w264508 τ

end w439130.w165611
