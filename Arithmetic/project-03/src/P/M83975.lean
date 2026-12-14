import Mathlib

namespace w242173.K

open MvPolynomial Cardinal

theorem w852263 {k k' L L' ι κ : Type} [Field k] [Field k'] [Field L] [Field L'] [Algebra k L]
    [Algebra k' L'] [IsAlgClosed L] [IsAlgClosed L'] {v : ι → L} {w : κ → L'}
    (w573381 : IsTranscendenceBasis k v) (hw : IsTranscendenceBasis k' w)
    (ψ : MvPolynomial ι k ≃+* MvPolynomial κ k') :
    ∃ σ : L ≃+* L', ∀ p, σ (aeval v p) = aeval w (ψ p) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v w573381
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  refine ⟨IsAlgClosure.equivOfEquiv L L' (w573381.1.aevalEquiv.symm.toRingEquiv.trans
    (ψ.trans hw.1.aevalEquiv.toRingEquiv)), fun p => ?_⟩
  rw [← w573381.1.algebraMap_aevalEquiv, ← hw.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem w208613 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] {a : L}
    (ha : Transcendental k a) :
    ∃ σ : L ≃+* L, (∀ c, σ (algebraMap k L c) = algebraMap k L c) ∧ σ a = a + 1 := by
  obtain ⟨t, h1, h2⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {a})
    (algebraicIndependent_unique_type_iff.mpr ha)
  let ψ : MvPolynomial t k ≃ₐ[k] MvPolynomial t k :=
    AlgEquiv.ofAlgHom (aeval fun i => X i + 1) (aeval fun i => X i - 1)
      (by ext1 i; simp) (by ext1 i; simp)
  obtain ⟨σ, hσ⟩ := w852263 h2 h2 ψ.toRingEquiv
  refine ⟨σ, fun c => ?_, ?_⟩
  · simpa [ψ] using hσ (C c)
  · simpa [ψ] using hσ (X ⟨a, h1 rfl⟩)

theorem w705410 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] (q : ℕ)
    [ExpChar k q] {a : L}
    (h : ∀ σ : L ≃+* L, (∀ c, σ (algebraMap k L c) = algebraMap k L c) → σ a = a) :
    ∃ n, a ^ q ^ n ∈ (algebraMap k L).range := by
  classical
  have ha : IsAlgebraic k a := by
    by_contra ha
    obtain ⟨σ, h1, h2⟩ := w208613 ha
    rw [h σ h1] at h2
    simp at h2
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure k L) L
  have m0 := minpoly.ne_zero ha.isIntegral
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q, Polynomial.natSepDegree_eq_of_isAlgClosed L,
    Finset.card_eq_one]
  refine ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun b hb => ?_⟩⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨m0, minpoly.aeval k a⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hb
  let a' : algebraicClosure k L := ⟨a, mem_algebraicClosure_iff.2 ha⟩
  let b' : algebraicClosure k L := ⟨b, mem_algebraicClosure_iff.2 ⟨_, m0, hb.2⟩⟩
  have e : minpoly k a' = minpoly k a :=
    (minpoly.algebraMap_eq (algebraMap (algebraicClosure k L) L).injective a').symm
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := k) (x := b') (y := a')
    (Algebra.IsAlgebraic.isAlgebraic _) (by
      apply (algebraMap (algebraicClosure k L) L).injective
      rw [e, map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact hb.2)
  obtain ⟨σ, hσ⟩ := w852263 ht ht (mapEquiv t τ.toRingEquiv)
  have h1 : ∀ x : algebraicClosure k L, σ x = τ x := fun x => by simpa using hσ (C x)
  have h2 := h1 a'
  rw [hτ] at h2
  refine h2.symm.trans (h σ fun c => ?_)
  have := h1 (algebraMap k _ c)
  rwa [τ.commutes] at this

theorem w316224 {k L L' : Type} [Field k] [Countable k] [Field L] [Field L'] [Algebra k L]
    [Algebra k L'] [IsAlgClosed L] [IsAlgClosed L'] (h : ℵ₀ < #L) (h' : #L = #L') :
    ∃ σ : L ≃+* L', ∀ a, σ (algebraMap k L a) = algebraMap k L' a := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k L'
  have c1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    mk_le_aleph0 h
  have c2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    mk_le_aleph0 (h' ▸ h)
  obtain ⟨e⟩ := Cardinal.eq.1 (c1.symm.trans (h'.trans c2))
  obtain ⟨σ, hσ⟩ := w852263 hs ht (renameEquiv k e).toRingEquiv
  exact ⟨σ, fun a => by simpa using hσ (C a)⟩

theorem w346533 {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x :=
  @w316224 L ℂ ℂ _ _ _ _ f.toAlgebra g.toAlgebra _ _
    (mk_complex ▸ aleph0_lt_continuum) rfl

open PrimeSpectrum Topology
end w242173.K
