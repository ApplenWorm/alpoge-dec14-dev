import P.M55303

noncomputable section
namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry IntermediateField v861911

open MvPolynomial in
theorem w036284 : w524510 := fun _ K _ _ _ k α h => by
  obtain ⟨s, hs, w573381⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {α})
    ((algebraicIndependent_singleton_iff (⟨α, rfl⟩ : ({α} : Set K))).2 h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ w573381
  let τ (i : ℕ) : MvPolynomial s k ≃ₐ[k] MvPolynomial s k := .ofAlgHom (aeval fun j => .X j + i)
    (aeval fun j => .X j - i) (algHom_ext fun j => by simp) (algHom_ext fun j => by simp)
  let σ (i) := IsAlgClosure.equivOfEquiv K K ((w573381.1.aevalEquiv.symm.trans (τ i)).trans w573381.1.aevalEquiv).toRingEquiv
  have e (i p) : σ i (aeval (↑) p) = aeval (↑) (τ i p) := by
    rw [← w573381.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← w573381.1.algebraMap_aevalEquiv]
    simp
  have e' (i) : σ i α = α + i := by simpa [τ] using e i (.X ⟨α, hs rfl⟩)
  exact ⟨σ, fun i l c => by simpa [e'] using c, fun i a ha =>
    show σ i (algebraMap k K ⟨a, ha⟩) = algebraMap k K ⟨a, ha⟩ by simpa [τ] using e i (C ⟨a, ha⟩)⟩

end w439130.w285463.v296206
