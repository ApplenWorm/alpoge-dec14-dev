import P.M38215

namespace w630365

namespace w743285

open MvPolynomial

theorem w672966 {k E L : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] [Field L]
    [Algebra k L] {N : ℕ} (S : Set (MvPolynomial (Fin N) k)) (x : Fin N → L) (hx : ∀ s ∈ S, aeval x s = 0)
    (a : MvPolynomial (Fin N) k) (ha : ∀ y : Fin N → E, (∀ s ∈ S, aeval y s = 0) → aeval y a = 0) :
    aeval x a = 0 := by
  classical
  by_contra hxa
  set σ := Fin N ⊕ Unit
  let φ : MvPolynomial σ k →ₐ[k] L := aeval (Sum.elim x fun _ => (aeval x a)⁻¹)
  let I : Ideal (MvPolynomial σ k) :=
    Ideal.span ((rename Sum.inl '' S) ∪ {rename Sum.inl a * X (Sum.inr ()) - 1})
  have w055459 : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro p (⟨s, hs, rfl⟩ | hp)
    · simp [φ, aeval_rename, Function.comp_def, hx s hs]
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      simp [φ, aeval_rename, Function.comp_def, hxa]
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ k) ∈ RingHom.ker φ := w055459 (h ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨w892880, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : Field (MvPolynomial σ k ⧸ w892880) := Ideal.Quotient.field w892880
  haveI : Algebra.FiniteType k (MvPolynomial σ k ⧸ w892880) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k w892880)
      (Ideal.Quotient.mkₐ_surjective k w892880)
  haveI : Module.Finite k (MvPolynomial σ k ⧸ w892880) :=
    finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ w892880) := inferInstance
  let ψ : MvPolynomial σ k →ₐ[k] E :=
    (IsAlgClosed.lift (R := k) (S := MvPolynomial σ k ⧸ w892880) (M := E)).comp (Ideal.Quotient.mkₐ k w892880)
  have hψ : ∀ p ∈ w892880, ψ p = 0 := fun p hp => by
    simp [ψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have w972214 : ∀ p ∈ I, ψ p = 0 := fun p hp => hψ p (hIM hp)
  have w293929 : ψ = aeval (ψ ∘ X) := aeval_unique ψ
  let y : Fin N → E := fun i => ψ (X (Sum.inl i))
  have hy : ∀ p : MvPolynomial (Fin N) k, aeval y p = ψ (rename Sum.inl p) := fun p => by
    rw [w293929, aeval_rename]; rfl
  have hyS : ∀ s ∈ S, aeval y s = 0 := fun s hs => by
    rw [hy]; exact w972214 _ (Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩))
  have h0 := w972214 (rename Sum.inl a * X (Sum.inr ()) - 1)
    (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
  rw [map_sub, map_mul, map_one, ← hy, ha y hyS, zero_mul, zero_sub] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

end w743285

end w630365
