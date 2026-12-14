import Mathlib
set_option autoImplicit false

namespace w341306.w455145
open Module
theorem lift {A B Ω : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [Field Ω] [IsAlgClosed Ω]
    (inj : Function.Injective (algebraMap A B)) (φ : A →+* Ω) (i : Function.Injective φ) : ∃ ψ : B →+* Ω, ∀ a, ψ (algebraMap A B a) = φ a := by
  let := φ.toAlgebra
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  let ψ : B →ₐ[A] Ω := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.commutes⟩
theorem int {R B Ω : Type} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B] [Algebra.IsIntegral R B] [Field Ω] [IsAlgClosed Ω]
    (inj : Function.Injective (algebraMap R B)) (φ : R →+* Ω) : ∃ ψ : B →+* Ω, ∀ a, ψ (algebraMap R B a) = φ a := by
  have := RingHom.ker_isPrime φ
  obtain ⟨q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (RingHom.ker φ) (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)
  obtain ⟨ψ, h⟩ := lift (B := B ⧸ q) Ideal.algebraMap_quotient_injective (Ideal.Quotient.lift (q.comap (algebraMap R B)) φ fun a h => e.le h)
    (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge)
  exact ⟨ψ.comp (Ideal.Quotient.mk q), fun a => h (Ideal.Quotient.mk _ a)⟩
theorem v236714 {S R E : Type} [CommRing S] [CommRing R] [CommRing E] (π : S →+* R) (s : Function.Surjective π) (β : S →+* E) (h : ∀ a, π a = 0 → β a = 0) :
    ∃ ψ : R →+* E, ∀ a, ψ (π a) = β a := ⟨π.liftOfSurjective s ⟨β, h⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
theorem fin (R B : Type) [CommRing R] [CommRing B] [IsDomain B] [Algebra R B] [h : Module.Finite R B] (inj : Function.Injective (algebraMap R B)) : ∃ r : ℕ,
    ∀ (F : Type) [Field F] (φ : R →+* F), ∃ (F' : IntermediateField F (AlgebraicClosure F)) (ψ : B →+* F'), FiniteDimensional F F' ∧ finrank F F' ≤ r ∧
      ∀ a, ψ (algebraMap R B a) = algebraMap F F' (φ a) := by
  classical
  obtain ⟨s, hs⟩ := h.fg_top
  refine ⟨s.card, fun F _ φ => ?_⟩
  obtain ⟨ψ, k⟩ := int inj ((algebraMap F (AlgebraicClosure F)).comp φ)
  have m : ∀ b, ψ b ∈ Submodule.span F (s.image ψ : Set (AlgebraicClosure F)) := fun b => by
    refine Submodule.span_induction (fun c q => Submodule.subset_span (Finset.mem_image_of_mem ψ q)) (map_zero ψ ▸ zero_mem _) (fun c d _ _ u v => map_add ψ c d ▸ add_mem u v)
      (fun a c _ u => ?_) (hs.ge (trivial : b ∈ ⊤))
    rw [Algebra.smul_def, map_mul, k, RingHom.comp_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ u
  have l : Subalgebra.toSubmodule (IntermediateField.adjoin F (Set.range ψ)).toSubalgebra ≤ Submodule.span F (s.image ψ : Set (AlgebraicClosure F)) := by
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, Algebra.adjoin_eq_span, Submodule.span_le]
    intro c q
    obtain ⟨b, rfl⟩ := (Submonoid.closure_le (S := MonoidHom.mrange ψ)).2 subset_rfl q
    exact m b
  exact ⟨IntermediateField.adjoin F (Set.range ψ), ψ.codRestrict _ fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩, Submodule.finiteDimensional_of_le l,
    (Submodule.finrank_mono l).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le), fun a => Subtype.ext (k a)⟩
theorem v108557 {B L E : Type} [CommRing B] [Field L] [Field E] (j : B →+* L) (inj : Function.Injective j) (ψ : B →+* E) {g : B} (w586492 : ψ g ≠ 0) :
    ∃ (A : Subring L) (χ : A →+* E), (j g)⁻¹ ∈ A ∧ ∀ b, ∃ h : j b ∈ A, χ ⟨_, h⟩ = ψ b := by
  have g1 : j g ≠ 0 := fun z => w586492 (by rw [inj (z.trans (map_zero j).symm), map_zero])
  let := invertibleOfNonzero (inv_ne_zero w586492)
  let := invertibleOfNonzero (inv_ne_zero g1)
  obtain ⟨χ, h⟩ := v236714 (Polynomial.eval₂RingHom j (j g)⁻¹).rangeRestrict (RingHom.rangeRestrict_surjective _) (Polynomial.eval₂RingHom ψ (ψ g)⁻¹) fun P z => by
    have u := (Polynomial.eval₂_reverse_eq_zero_iff j (j g)⁻¹ P).2 (congrArg Subtype.val z)
    refine (Polynomial.eval₂_reverse_eq_zero_iff ψ (ψ g)⁻¹ P).1 ?_
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_at_apply] at u ⊢
    rw [inj (u.trans (map_zero j).symm), map_zero]
  exact ⟨_, χ, ⟨Polynomial.X, Polynomial.eval₂_X _ _⟩, fun b => ⟨⟨Polynomial.C b, Polynomial.eval₂_C _ _⟩,
    (congrArg χ (Subtype.ext (Polynomial.eval₂_C _ _).symm)).trans ((h (Polynomial.C b)).trans (Polynomial.eval₂_C _ _))⟩⟩
theorem w124419 {R L κ : Type} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [Algebra.IsAlgebraic R L] [Finite κ] (inj : Function.Injective (algebraMap R L)) (T : κ → L) :
    ∃ (g : R) (r : ℕ), g ≠ 0 ∧ ∀ (F : Type) [Field F] (φ : R →+* F), φ g ≠ 0 → ∃ (F' : IntermediateField F (AlgebraicClosure F)) (A : Subring L) (ψ : A →+* F'),
      FiniteDimensional F F' ∧ finrank F F' ≤ r ∧ (∀ j, T j ∈ A) ∧ ∀ a, ∃ h : algebraMap R L a ∈ A, ψ ⟨_, h⟩ = algebraMap F F' (φ a) := by
  obtain ⟨g, w586492, hg⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (Set.finite_range T).toFinset
  let B := Algebra.adjoin R (Set.range fun j => g • T j)
  have : Module.Finite R B := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) fun _ ⟨j, e⟩ => e ▸ hg _ ((Set.Finite.mem_toFinset _).2 ⟨j, rfl⟩)
  obtain ⟨r, h⟩ := fin R B fun a b e => inj (congrArg Subtype.val e)
  refine ⟨g, r, w586492, fun F _ φ n => ?_⟩
  obtain ⟨F', ψ, f, l, k⟩ := h F φ
  obtain ⟨A, χ, u, v⟩ := v108557 B.val.toRingHom Subtype.val_injective ψ (g := algebraMap R B g) (by rw [k]; exact (map_ne_zero _).2 n)
  refine ⟨F', A, χ, f, l, fun j => ?_, fun a => (v (algebraMap R B a)).imp fun _ e => e.trans (k a)⟩
  have w : (algebraMap R L g)⁻¹ * g • T j ∈ A := A.mul_mem u (v ⟨g • T j, Algebra.subset_adjoin ⟨j, rfl⟩⟩).1
  rwa [Algebra.smul_def, inv_mul_cancel_left₀ ((map_ne_zero_iff _ inj).2 w586492)] at w
open MvPolynomial in
theorem w306737 (K L ι κ : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : ι → K) (T : κ → L)
    (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : ∃ (u : MvPolynomial ι ℚ) (r : ℕ), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ∃ (F' : Type) (_ : Field F') (_ : NumberField F') (_ : Algebra F F') (A : Subring L) (ψ : A →+* F'),
      finrank F F' ≤ r ∧ (∀ j, T j ∈ A) ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap K L (aeval x P) ∈ A, ψ ⟨_, h⟩ = algebraMap F F' (aeval y P) := by
  let R := Algebra.adjoin ℚ (Set.range x)
  have : Algebra.IsAlgebraic R K := ⟨fun a => IntermediateField.isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : IntermediateField.adjoin ℚ (Set.range x)))⟩
  have := Algebra.IsAlgebraic.trans R K L
  obtain ⟨g, r, w586492, h⟩ := w124419 (R := R) ((algebraMap K L).injective.comp Subtype.val_injective) T
  have e := Algebra.adjoin_range_eq_range_aeval ℚ x
  let π : MvPolynomial ι ℚ →+* R := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom.codRestrict R fun P => e.ge ⟨P, rfl⟩
  have s : Function.Surjective π := fun a => (e.le a.2).imp fun _ => Subtype.ext
  obtain ⟨u, rfl⟩ := s g
  refine ⟨u, r, fun z => w586492 (Subtype.ext z), fun F _ _ y k n => ?_⟩
  obtain ⟨φ, hφ⟩ := v236714 π s (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom fun P z => k P (congrArg Subtype.val z)
  obtain ⟨F', A, ψ, f, l, m, v⟩ := h F φ ((hφ u).trans_ne n)
  exact ⟨F', _, NumberField.of_module_finite F F', _, A, ψ, l, m, fun P => (v (π P)).imp fun _ q => q.trans (congrArg _ (hφ P))⟩
end w341306.w455145
