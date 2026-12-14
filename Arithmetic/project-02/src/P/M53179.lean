import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

open IntermediateField in
theorem w113920 : w631774 := by
  intro _ L Ω F _ _ _ _ _ _ t ht hg C W hW hs
  have w528699 : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.w144029, Algebra.smul_def]
  have sp : Submodule.span Ω {q | q ∈ W ∧ ∀ γ, C.ρ γ q = q} = W := by
    refine le_antisymm (Submodule.span_le.2 fun q h => h.1) fun q hq => by_contra fun c => ?_
    obtain ⟨φ, w143137, w864767⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
    obtain ⟨N, hN⟩ := C.cont q
    have := N.2
    let H : Subgroup (Ω ≃ₐ[C.N.1] Ω) := fixingSubgroup _ (N.1 : Set Ω)
    let res : (Ω ≃ₐ[C.N.1] Ω) ⧸ H → N.1 →ₐ[L⟮t⟯] Ω := fun x => (x.out.toAlgHom.restrictScalars _).comp N.1.val
    have inj : Function.Injective res := fun x y h => by
      rw [← x.out_eq', ← y.out_eq']
      refine QuotientGroup.eq.2 ((_root_.mem_fixingSubgroup_iff _).2 fun a ha => ?_)
      exact x.out.symm_apply_eq.2 (DFunLike.congr_fun h ⟨a, ha⟩).symm
    have : Fintype ((Ω ≃ₐ[C.N.1] Ω) ⧸ H) := Fintype.ofInjective res inj
    have co : ∀ (a : N.1) γ, C.ρ (QuotientGroup.mk (s := H) γ).out (a.1 • q) = C.ρ γ (a.1 • q) := fun a γ => by
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H γ
      have h1 := (_root_.mem_fixingSubgroup_iff _).1 h.2
      rw [e, map_mul, RingAut.mul_apply, w528699 h, hN h h1, show h.1 a.1 = a from h1 _ a.2]
    have := linearIndependent_iff'.1 ((linearIndependent_algHom_toLinearMap L⟮t⟯ N.1 Ω).comp res inj) Finset.univ
      (fun x => φ (C.ρ x.out q)) (LinearMap.ext fun a => by
        have : φ (∑ x : _ ⧸ H, C.ρ x.out (a.1 • q)) = 0 := w864767.le (Submodule.mem_map_of_mem (Submodule.subset_span
          ⟨W.sum_mem fun x _ => hs _ _ (W.smul_mem _ hq), fun γ => by
            rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm γ) fun x : _ ⧸ H => C.ρ x.out (a.1 • q)]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, co, smul_eq_mul, map_mul]
            rfl⟩))
        simpa [w528699, res, mul_comm] using this) (QuotientGroup.mk 1) (Finset.mem_univ _)
    have e := co 1 1
    simp only [OneMemClass.coe_one, one_smul, map_one, RingAut.one_apply] at e
    exact w143137 (e ▸ this)
  have : Module.Finite Ω (Submodule.span Ω {q | q ∈ W ∧ ∀ γ, C.ρ γ q = q}) := by rwa [sp]
  obtain ⟨e, e1, e2, w694113⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω {q | q ∈ W ∧ ∀ γ, C.ρ γ q = q}
  refine ⟨_, e, e2.trans sp, w694113, fun γ i => (e1 i).2 γ, fun a => ?_⟩
  simp only [map_sum, w528699, fun γ i => (e1 i).2 γ]
  refine ⟨fun h i => ?_, fun h γ => Finset.sum_congr rfl fun i _ => by rw [show γ (a i) = a i from γ.commutes ⟨_, h i⟩]⟩
  have := ht.char
  have := ht.closed
  have := ht.alg
  have : CharZero C.N.1 := charZero_of_injective_algebraMap (algebraMap L C.N.1).injective
  have : Algebra.IsAlgebraic C.N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) _
  have : IsAlgClosure C.N.1 Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C.N.1) (a i)).2 fun γ =>
    Fintype.linearIndependent_iffₛ.1 w694113 _ _ (h γ) i
  exact hy ▸ y.2

end w439130.w902588.w880667
