import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w949994
open MvPolynomial Set

theorem v418731 {R L τ : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R] [Field L] (φ : R →+* L) (N : MvPolynomial τ L) (w314287 : N ≠ 0)
    (h : ∀ α, ∃ a b, N.coeff α = φ a / φ b) : ∃ c ≠ (0 : L), ∃ P : MvPolynomial τ R, (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ N = C c * map φ P := by
  obtain ⟨b, w277002, P, e⟩ : ∃ b, φ b ≠ 0 ∧ ∃ P, C (φ b) * N = map φ P := by
    rw [N.as_sum]
    refine Finset.sum_induction _ (fun N => ∃ b, φ b ≠ 0 ∧ ∃ P, C (φ b) * N = map φ P) ?_ ⟨1, by simp, 0, by simp⟩ fun α m => ?_
    · rintro A B ⟨a, a0, P, e⟩ ⟨b, w277002, Q, e'⟩
      refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero a0 w277002, C b * P + C a * Q, ?_⟩
      simp only [map_add, map_mul, map_C, ← e, ← e']
      ring
    · obtain ⟨a, b, e⟩ := h α
      have w277002 : φ b ≠ 0 := fun z => mem_support_iff.1 m (by rw [e, z, div_zero])
      exact ⟨b, w277002, monomial α a, by rw [C_mul_monomial, map_monomial, e, mul_div_cancel₀ _ w277002]⟩
  obtain ⟨α, hα⟩ := ne_zero_iff.1 w314287
  obtain ⟨_, ⟨c, P, e, rfl⟩, w544947⟩ := (wellFounded_dvdNotUnit (α := R)).has_min {x | ∃ c P, N = C c * map φ P ∧ x = P.coeff α}
    ⟨_, (φ b)⁻¹, P, by rw [← e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ w277002, C_1, one_mul], rfl⟩
  refine ⟨c, fun z => w314287 (by rw [e, z, C_0, zero_mul]), P, fun q hq => by_contra fun u => ?_, e⟩
  obtain ⟨Q, rfl⟩ := (C_dvd_iff_dvd_coeff q P).2 hq
  refine w544947 _ ⟨c * φ q, Q, by rw [e, map_mul, map_C, C_mul, mul_assoc], rfl⟩ ⟨fun z => hα ?_, q, u, by rw [coeff_C_mul, mul_comm]⟩
  rw [e, coeff_C_mul, coeff_map, coeff_C_mul, z, mul_zero, map_zero, mul_zero]

theorem w225675 {F K L τ : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [FiniteDimensional F K] [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosure K L] (G : MvPolynomial τ K) :
    (∀ α, (∏ᶠ s : K →ₐ[F] L, map s.toRingHom G).coeff α ∈ range (algebraMap F L)) ∧
      (∏ᶠ s : K →ₐ[F] L, map s.toRingHom G = 0 ↔ G = 0) := by
  have : IsAlgClosure F L := IsAlgClosure.ofAlgebraic F K _
  rw [finprod_eq_prod_of_fintype]
  refine ⟨fun α => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_, ?_⟩
  · have : map σ.toAlgHom.toRingHom (∏ s : K →ₐ[F] L, map s.toRingHom G) = ∏ s : K →ₐ[F] L, map s.toRingHom G := by
      rw [map_prod]
      exact Fintype.prod_equiv (AlgEquiv.arrowCongr AlgEquiv.refl σ) _ _ fun s => map_map _ _ _
    have := congrArg (·.coeff α) this
    simp only [coeff_map] at this
    exact this
  · rw [Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨s, _, e⟩ => map_injective _ s.toRingHom.injective (e.trans (map_zero _).symm), fun e => ⟨IsScalarTower.toAlgHom F K _, Finset.mem_univ _, by rw [e, map_zero]⟩⟩

theorem fin {k K ι : Type} [Field k] [Field K] [Algebra k K] (fg : (⊤ : IntermediateField k K).FG) {y : ι → K} (h : IsTranscendenceBasis k y) :
    FiniteDimensional (IntermediateField.adjoin k (range y)) K := by
  have := IntermediateField.fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k (IntermediateField.adjoin k (range y)) K
  have := h.isAlgebraic_field
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem w915236 {k K ι τ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (fg : (⊤ : IntermediateField k K).FG) {y : ι → K} (h : IsTranscendenceBasis k y)
    (G : MvPolynomial τ K) (N : MvPolynomial τ (AlgebraicClosure K)) (e : N = ∏ᶠ s : K →ₐ[IntermediateField.adjoin k (range y)] AlgebraicClosure K, map s.toRingHom G) :
    (∀ α, N.coeff α ∈ IntermediateField.adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (G ≠ 0 ↔ ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k),
      (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ N = C c * map (aeval (algebraMap K (AlgebraicClosure K) ∘ y) : MvPolynomial ι k →ₐ[k] _).toRingHom P) := by
  have := fin fg h
  obtain ⟨a1, a2⟩ := w225675 (F := IntermediateField.adjoin k (range y)) (L := AlgebraicClosure K) G
  rw [← e] at a1 a2
  have m : ∀ α, N.coeff α ∈ IntermediateField.adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) := fun α => by
    obtain ⟨x, hx⟩ := a1 α
    rw [range_comp, ← hx]
    exact (IntermediateField.adjoin_map k (range y) (IsScalarTower.toAlgHom k K (AlgebraicClosure K))).le ⟨x, x.2, rfl⟩
  refine ⟨m, fun g => v418731 _ N (mt a2.1 g) fun α => (IntermediateField.mem_adjoin_range_iff k _ _).1 (m α), fun ⟨c, c0, P, p, e'⟩ g => ?_⟩
  rw [a2.2 g, eq_comm, mul_eq_zero, C_eq_zero] at e'
  have : P = 0 := map_injective _ (h.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    ((e'.resolve_left c0).trans (map_zero _).symm)
  exact not_isUnit_zero (p 0 fun α => by simp [this])

end w258468.w949994
