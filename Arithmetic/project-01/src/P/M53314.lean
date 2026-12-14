import Mathlib
set_option autoImplicit false

namespace w675311.w999620
open MvPolynomial
variable {ι K : Type} [Field K]

theorem v929462 [CharZero K] (x : ι → K) (h : IntermediateField.adjoin ℚ (Set.range x) = ⊤) : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A)
    (_ : CharZero A) (_ : Algebra A K) (_ : IsFractionRing A K) (π : MvPolynomial ι ℤ →+* A), Function.Surjective π ∧
      (∀ P, algebraMap A K (π P) = aeval x P) ∧ ∀ (R : Type) [CommRing R] (y : ι → R),
        (∀ P : MvPolynomial ι ℤ, aeval x P = 0 → aeval y P = 0) → ∃ φ : A →+* R, ∀ P, φ (π P) = aeval y P := by
  let f := (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom
  let _ : Algebra (MvPolynomial ι ℤ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have inj := RingHom.kerLift_injective f
  have : FaithfulSMul (MvPolynomial ι ℤ ⧸ RingHom.ker f) K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have fr : IsFractionRing (MvPolynomial ι ℤ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    have m : z ∈ (Subfield.closure (Set.range x)).toIntermediateField (K := ℚ) fun q => SubfieldClass.ratCast_mem _ q :=
      IntermediateField.adjoin_le_iff.2 Subfield.subset_closure (h.ge IntermediateField.mem_top)
    have l : Subring.closure (Set.range x) ≤ f.range := Subring.closure_le.2 (Set.range_subset_iff.2 fun i => ⟨X i, aeval_X _ _⟩)
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 m
    obtain ⟨p, rfl⟩ := l ha
    obtain ⟨q, rfl⟩ := l hb
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, rfl⟩
  exact ⟨_, inferInstance, inj.isDomain _, (RingHom.kerLift f).charZero, inferInstance, fr, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective,
    fun _ => rfl, fun R _ y hy => ⟨Ideal.Quotient.lift _ (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] R).toRingHom hy, fun _ => rfl⟩⟩

theorem v807956 (A₀ : Type) [CommRing A₀] [IsDomain A₀] [Algebra A₀ K] [IsFractionRing A₀ K] (T : Set K) (hT : T.Finite) : ∃ u ≠ (0 : A₀),
    ∃ (A : Type) (_ : CommRing A) (j : A₀ →+* A) (e : A →+* K), Function.Injective e ∧ T ⊆ Set.range e ∧ (∀ a, e (j a) = algebraMap A₀ K a) ∧
      ∀ (R : Type) [CommRing R] (φ : A₀ →+* R), IsUnit (φ u) → ∃ ψ : A →+* R, ∀ a, ψ (j a) = φ a := by
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A₀) hT.toFinset
  have un := IsLocalization.map_units K u
  have e1 := IsLocalization.Away.lift_eq (S := Localization.Away u.1) u.1 un
  refine ⟨u, nonZeroDivisors.coe_ne_zero u, Localization.Away u.1, inferInstance, algebraMap _ _, IsLocalization.Away.lift u.1 un, ?_, fun t ht => ?_,
    e1, fun R _ φ h => ⟨IsLocalization.Away.lift u.1 h, IsLocalization.Away.lift_eq u.1 h⟩⟩
  · exact IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers u.1) _ _ fun a h => by
      rw [e1, map_eq_zero_iff _ (IsFractionRing.injective A₀ K)] at h
      rw [h, map_zero]
  · obtain ⟨a, ha⟩ := hu t (hT.mem_toFinset.2 ht)
    refine ⟨algebraMap _ _ a * IsLocalization.Away.invSelf u.1, ?_⟩
    rw [map_mul, e1, ha, Algebra.smul_def, mul_right_comm, ← e1, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

theorem mono {a b c : ℕ} {M : ℝ} (h : 1 ≤ M) (ha : a ≤ c) (hb : b ≤ c) : a * M ^ b ≤ c * M ^ c := by gcongr

theorem w236842 (P : MvPolynomial ι ℤ) : ∃ c : ℕ, ∀ (y : ι → ℂ) (M : ℝ), 1 ≤ M → (∀ i, ‖y i‖ ≤ M) → ‖aeval y P‖ ≤ c * M ^ c := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, fun y M h _ => le_trans (by simp) (mono (a := a.natAbs) (b := 0) h le_rfl (Nat.zero_le _))⟩
  | add p q a b =>
    obtain ⟨c, a⟩ := a
    obtain ⟨c', b⟩ := b
    refine ⟨c + c', fun y M h k => ?_⟩
    rw [map_add, Nat.cast_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((a y M h k).trans ?_) ((b y M h k).trans ?_)) <;> gcongr <;> omega
  | mul_X p s a =>
    obtain ⟨c, a⟩ := a
    refine ⟨c + 1, fun y M h k => le_trans ?_ (mono h c.le_succ le_rfl)⟩
    rw [map_mul, aeval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (a y M h k) (k s) (norm_nonneg _) (by positivity)

theorem v952775 (c r : ℕ) : ∃ c' : ℕ, ∀ H : ℝ, 1 ≤ H → ∃ B, 1 ≤ B ∧ c * H ^ c ≤ B ∧ B * B ^ r ≤ c' * H ^ c' := by
  refine ⟨(c + 1) ^ (r + 1) + c * (r + 1), fun H h => ⟨(c + 1 : ℕ) * H ^ c, one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 c.succ_pos)
    (one_le_pow₀ h), by gcongr; omega, le_trans (le_of_eq ?_) (mono h le_self_add le_add_self)⟩⟩
  rw [← pow_succ', mul_pow, ← pow_mul, Nat.cast_pow]

theorem int {L : Type} [CommRing L] {y : ι → L} (h : ∀ i, IsIntegral ℤ (y i)) (P : MvPolynomial ι ℤ) : IsIntegral ℤ (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact isIntegral_algebraMap
  | add p q a b => rw [map_add]; exact a.add b
  | mul_X p s a => rw [map_mul, aeval_X]; exact a.mul (h s)

theorem v284890 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ι → R) (P : MvPolynomial ι ℤ) : f (aeval y P) = aeval (fun i => f (y i)) P :=
  comp_aeval_apply y f.toIntAlgHom P

theorem v791575 (O : ValuationSubring K) (w z : O) (h : O.valuation ((w : K) * z) = 1) : IsUnit w :=
  isUnit_of_mul_isUnit_left ((O.valuation_eq_one_iff (w * z)).2 h)

end w675311.w999620
