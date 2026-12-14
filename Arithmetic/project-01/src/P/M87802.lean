import P.M98976
import P.M89297
import P.M66894
import P.M82723

namespace w242173

open w217432
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : w340002 →+* Ω}
variable [IsAlgClosed Ω]

theorem w494685 [Algebra w340002 Ω] {s : Set Ω} (hs : IsTranscendenceBasis w340002 ((↑) : s → Ω))
    (τ : MvPolynomial s w340002 ≃+* MvPolynomial s w340002) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem v230108 (e : w340002 →+* Ω) (σ : RingAut w340002) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis w340002 Ω
  obtain ⟨ψ, h⟩ := w494685 hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end w242173
