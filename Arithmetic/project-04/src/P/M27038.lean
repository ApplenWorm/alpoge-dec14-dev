module
public import P.M51505

@[expose] public section

namespace w439130.v262029.v131027

open w387988 w351061 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace w179520

noncomputable def w076985 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (w022650 k g (Sum.map (⇑u⁻¹) id j) x)

theorem w641950 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (w076985 k g σ u x) P =
      σ (MvPolynomial.aeval (w022650 k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (w076985 k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (w022650 k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [w076985]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem w724718 (w460386 : w775784) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (w022650 k fun i => g i) P = 0) :
    MvPolynomial.aeval (w076985 k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have w221627 : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := w460386 N ι k g σ.symm u⁻¹ hN hk' w221627 P hP
  rw [w641950]
  rw [h]
  simp

end w179520

open w179520 in
theorem w637572 : w179520 := by
  intro w460386 N ι _ k g σ u τ μ hN hk hcoeff
  set w083519 := w022650 k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (w076985 k (fun i => g i) σ u (τ, μ))
  have hA : w291090 k (fun i => g i) = (MvPolynomial.aeval w083519).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ w083519
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] w291090 k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval w083519).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval w083519).rangeRestrict_surjective
  have w107972 : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval w083519 P := fun P => rfl
  have w441061 : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval w083519 P = 0 := by
      rw [← w107972]
      exact congrArg Subtype.val hP
    exact w724718 w460386 (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ w441061
  have hgen : ∀ j, ψ (w196251 k (fun i => g i) j) = w076985 k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : w196251 k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [w107972]
      simp [w196251, w083519]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [w076985, w022650, w238596]
  · rw [hgen]; simp [w076985, w022650, w238596]
  · rw [hgen]; simp [w076985, w022650, w238596]

end w439130.v262029.v131027
