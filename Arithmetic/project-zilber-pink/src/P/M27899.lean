import P.M58251
set_option autoImplicit false
noncomputable section
namespace w228282.w260135.w675311
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem w553268 (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (w196953 n K), P ≠ 0 ∧ P.eval₂ (v034202 hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let w425015 : Algebra.adjoin K (Set.range a) →+* w196953 n K :=
    (algebraMap (MvPolynomial (Fin n) K) (w196953 n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have w018247 : Function.Injective w425015 :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (w196953 n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (v034202 hind).comp w425015 = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show v034202 hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [w421054, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map w425015, (Polynomial.map_ne_zero_iff w018247).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end w228282.w260135.w675311
