import P.M76733

noncomputable section

namespace w439130.w902588.v819083

open Module TensorProduct

theorem w458075 : w933725 := by
  intro _ w819823 g hg Ω F _ _ _ _ hG K _ i p hp
  obtain ⟨w245098, w477261, hind⟩ := w819823 g hg Ω F hG
  let A := w265185 Ω F
  let U := w960936 Ω F
  let _ : Algebra A U :=
    ((algebraMap A F).codRestrict U.toSubring fun μ => (w245098 μ.1).2 μ.2).toAlgebra
  let _ : Algebra A K := (i.comp (algebraMap A Ω)).toAlgebra
  let incl : U →ₐ[A] F := { U.subtype with commutes' := fun _ => rfl }
  let m : Ω ⊗[A] U →ₐ[Ω] F := Algebra.TensorProduct.lift (Algebra.ofId Ω F) incl fun _ _ => Commute.all _ _
  let i' : Ω →ₐ[A] K := { i with commutes' := fun _ => rfl }
  let p' : U →ₐ[A] K := { p with commutes' := fun μ => hp μ.1 (algebraMap A U μ) rfl }
  let n : Ω ⊗[A] U →ₐ[A] K := Algebra.TensorProduct.lift i' p' fun _ _ => Commute.all _ _
  let b := Basis.ofVectorSpace A U
  let B := Algebra.TensorProduct.basis Ω b
  have hB : ∀ l, m (B l) = (b l : F) := fun l => by
    simp only [B, m, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hli : LinearIndependent Ω fun l => (b l : F) := by
    classical
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    refine hind s (fun l => (b l : F)) (fun l => (b l).2) fun c hc hsum => ?_
    let μ : s → A := fun l => ⟨c l, hc l⟩
    have h0 : ∑ l, μ l • b l = 0 := by
      apply Subtype.ext
      simp only [Algebra.smul_def] at hsum ⊢
      push_cast
      exact hsum
    have hs := Fintype.linearIndependent_iff.mp
      (b.linearIndependent.comp (Subtype.val : s → _) Subtype.val_injective) μ h0
    funext l
    exact congrArg Subtype.val (hs l)
  have hinj : Function.Injective m := by
    exact LinearMap.injective_of_linearIndependent (f := m.toLinearMap) (v := B) B.span_eq
      (by convert hli using 1; funext l; exact hB l)
  have hsurj : Function.Surjective m := by
    intro x
    have hx : x ∈ Submodule.span Ω (U : Set F) := w477261 ▸ Submodule.mem_top
    have hr : Submodule.span Ω (U : Set F) ≤ LinearMap.range m.toLinearMap := by
      rw [Submodule.span_le]
      intro u hu
      refine ⟨1 ⊗ₜ ⟨u, hu⟩, ?_⟩
      simp only [AlgHom.toLinearMap_apply, m, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    exact hr hx
  have hm1 : ∀ c, m (c ⊗ₜ 1) = algebraMap Ω F c := fun c => by simp [m]
  have w304552 : ∀ f : U, m (1 ⊗ₜ f) = f.1 := fun f => by
    simp only [m, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  let e := RingEquiv.ofBijective m ⟨hinj, hsurj⟩
  refine ⟨n.toRingHom.comp e.symm.toRingHom, fun c => ?_, fun f => ?_⟩
  · have : e.symm (algebraMap Ω F c) = c ⊗ₜ 1 := by
      rw [← hm1]
      exact e.symm_apply_apply (c ⊗ₜ 1)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, this, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, n, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  · have : e.symm f.1 = 1 ⊗ₜ f := by
      rw [← w304552]
      exact e.symm_apply_apply (1 ⊗ₜ f)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, this, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, n, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

end w439130.w902588.v819083
