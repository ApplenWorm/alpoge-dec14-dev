import Mathlib
set_option autoImplicit false

namespace w675311.B.w778720
open MvPolynomial IntermediateField Set
variable {K R R₂ ι : Type} [Field K] [Field R] [Field R₂] [Algebra K R] [Algebra K R₂]
theorem v939934 {y : ι → R} {y₂ : ι → R₂} (t : adjoin K (range y) = ⊤) (t₂ : adjoin K (range y₂) = ⊤) (h : ∀ P : MvPolynomial ι K, aeval y P = 0 ↔ aeval y₂ P = 0) : Nonempty (R ≃ₐ[K] R₂) := by
  let I := RingHom.ker (aeval y : MvPolynomial ι K →ₐ[K] R)
  have l : ∀ {S : Type} [Field S] [Algebra K S] {z : ι → S}, adjoin K (range z) = ⊤ → (∀ P : MvPolynomial ι K, aeval y P = 0 ↔ aeval z P = 0) →
      Nonempty (FractionRing (MvPolynomial ι K ⧸ I) ≃ₐ[K] S) := fun {S} _ _ z t h => by
    have := RingHom.ker_isPrime (aeval y : MvPolynomial ι K →ₐ[K] R)
    have i : Function.Injective (Ideal.Quotient.liftₐ I (aeval z) fun P => (h P).1) := RingHom.lift_injective_of_ker_le_ideal I (fun P => (h P).1) fun P => (h P).2
    let f : FractionRing (MvPolynomial ι K ⧸ I) →ₐ[K] S := IsFractionRing.liftAlgHom i
    exact ⟨.ofBijective f ⟨f.toRingHom.injective, AlgHom.fieldRange_eq_top.1 (top_unique (t.ge.trans (adjoin_le_iff.2 (forall_mem_range.2 fun k => AlgHom.mem_fieldRange.2
      ⟨algebraMap _ _ (Ideal.Quotient.mk I (X k)), (IsFractionRing.lift_algebraMap (g := (Ideal.Quotient.liftₐ I (aeval z) fun P => (h P).1).toRingHom) i _).trans (aeval_X _ _)⟩))))⟩⟩
  obtain ⟨e⟩ := l t fun _ => Iff.rfl
  obtain ⟨e'⟩ := l t₂ h
  exact ⟨e.symm.trans e'⟩
theorem w443571 [Fintype ι] {P : MvPolynomial ι K} {d : ℕ} (h : P.IsHomogeneous d) (c : R) (x : ι → R) : aeval (c • x) P = c ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have : ∑ i, α i = d := by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w575453 [Fintype ι] (l : ι) (P : MvPolynomial ι K) : ∃ Q : MvPolynomial ι K, Q.IsHomogeneous P.totalDegree ∧ ∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), x l ≠ 0 →
    (aeval x Q = 0 ↔ aeval ((x l)⁻¹ • x) P = 0) := by
  have h : (∑ k ∈ Finset.range (P.totalDegree + 1), X l ^ (P.totalDegree - k) * homogeneousComponent k P).IsHomogeneous P.totalDegree := .sum _ _ _ fun k m => by
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.1 m))] using ((isHomogeneous_X K l).pow (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
  refine ⟨_, h, fun S _ _ x n => ?_⟩
  rw [← mul_eq_zero_iff_left (pow_ne_zero P.totalDegree (inv_ne_zero n)), ← w443571 h]
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [n]
theorem w225675 {x : ι → R} {l : ι} (n : x l ≠ 0) (t : adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : adjoin K (range ((x l)⁻¹ • x)) = ⊤ := top_unique (t.ge.trans (adjoin_le_iff.2 (by
  rintro _ ⟨i, j, rfl⟩
  rw [← mul_div_mul_left _ _ (inv_ne_zero n)]
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))))
theorem v704198 [Finite ι] {x : ι → R} (t : adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  t ▸ fg_adjoin_of_finite ((finite_range fun p : ι × ι => x p.1 / x p.2).subset fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)
end w675311.B.w778720
