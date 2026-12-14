module
public import P.M98072
public import P.M54182

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w161533
open Polynomial w439130.V w439130.V.w618655 w439130.w642147.w451509.w930078 v570094

variable {π S : Type} [Field S] {s : ℕ}

theorem w456361 (p : π → S) (H : MvPolynomial (π ⊕ Fin s) ℤ) :
    spec p H = MvPolynomial.map (MvPolynomial.aeval p).toRingHom (split H) := by
  have h : (spec (s := s) p) = (MvPolynomial.map (MvPolynomial.aeval p).toRingHom).comp
      ((MvPolynomial.sumAlgEquiv ℤ (Fin s) π).toRingHom.comp (MvPolynomial.rename Sum.swap).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec]
    · intro v
      cases v <;> simp [spec]
  exact RingHom.congr_fun h H

theorem w764014 (p : π → S) (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    F.map (spec p) = 0 ↔ ∀ k μ, MvPolynomial.aeval p ((split (F.coeff k)).coeff μ) = 0 := by
  constructor
  · intro h k μ
    have h1 := congrArg (fun q => (q.coeff k).coeff μ) h
    simpa [w456361, MvPolynomial.coeff_map] using h1
  · intro h
    ext k μ
    simpa [w456361, MvPolynomial.coeff_map] using h k μ

theorem w777818 (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) (r : ℕ) (hF : ∀ k, v992012 r (F.coeff k)) :
    ∃ (κ : Type) (_ : Fintype κ) (E : κ → MvPolynomial π ℤ), (∀ i, v992012 r (E i)) ∧
      ∀ (S : Type) [Field S] (p : π → S), F.map (spec p) = 0 ↔ ∀ i, MvPolynomial.aeval p (E i) = 0 := by
  classical
  refine ⟨Σ k : Fin (F.natDegree + 1), (split (F.coeff k)).support, inferInstance,
    fun i => (split (F.coeff i.1)).coeff i.2, fun i => w198968 (hF _) _, fun S _ p => ?_⟩
  rw [w764014]
  constructor
  · intro h i
    exact h _ _
  · intro h k μ
    by_cases hk : k ≤ F.natDegree
    · by_cases hμ : μ ∈ (split (F.coeff k)).support
      · exact h ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨μ, hμ⟩⟩
      · rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp [split]

end w439130.v262029.w988133.v645707.w161533
