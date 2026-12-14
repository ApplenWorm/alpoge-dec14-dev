import P.M66415

namespace w439130.w705092.Core

open MvPolynomial Set

private lemma w029783 {n : ℕ} {Z : Set (Fin n → ℂ)} (w512847 : Z.Infinite) :
    ∃ i : Fin n, ((fun ξ : Fin n → ℂ => ξ i) '' Z).Infinite := by
  by_contra h
  simp only [not_exists] at h
  apply w512847
  refine (Set.Finite.pi (t := fun i => (fun ξ : Fin n → ℂ => ξ i) '' Z)
    fun i => Set.not_infinite.mp (h i)).subset ?_
  intro ξ hξ
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  exact fun i => ⟨ξ, hξ, rfl⟩

private lemma w060488 {n : ℕ} {Z : Set (Fin n → ℂ)} {i : Fin n}
    (w512847 : ((fun ξ : Fin n → ℂ => ξ i) '' Z).Infinite) {f : Polynomial ℂ} (hf : f ≠ 0) :
    ∃ ξ ∈ Z, f.eval (ξ i) ≠ 0 := by
  obtain ⟨c, ⟨ξ, hξ, rfl⟩, hc⟩ := (w512847.sdiff (Polynomial.finite_setOfPred_isRoot hf)).nonempty
  exact ⟨ξ, hξ, hc⟩

private lemma w792426 {n : ℕ} (ξ : Fin n → ℂ) (i : Fin n) (f : Polynomial ℂ) :
    MvPolynomial.eval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ) f) = f.eval (ξ i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp

private lemma w062506 {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]
    (ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K) (Δ : MvPolynomial (Fin n) ℂ) (i : Fin n)
    (w592256 : Transcendental ℂ (ψ (X i)))
    (hgen : ∀ x : K, ∃ (Q : MvPolynomial (Fin n) ℂ) (k : ℕ) (f : Polynomial ℂ),
      x = ψ Q * (ψ Δ ^ k * Polynomial.aeval (ψ (X i)) f)⁻¹) :
    IsTranscendenceBasis ℂ ![ψ (X i)] ∧
      IntermediateField.adjoin ℂ (range fun j => ψ (X j)) = ⊤ := by
  set u : Fin n → K := fun j => ψ (X j)
  have w835976 : ∀ Q, MvPolynomial.aeval u Q = ψ Q := by
    intro Q
    rw [MvPolynomial.aeval_unique ψ]
    rfl
  constructor
  ·
    set L := IntermediateField.adjoin ℂ (range ![u i])
    have hL : ∀ f : Polynomial ℂ, (Polynomial.aeval (u i) f)⁻¹ ∈ (⊥ : Subalgebra L K) := by
      intro f
      have hmem : u i ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩
      have : Polynomial.aeval (u i) f = algebraMap L K (Polynomial.aeval (⟨u i, hmem⟩ : L) f) :=
        Polynomial.aeval_algebraMap_apply K (⟨u i, hmem⟩ : L) f
      rw [this, ← map_inv₀]
      exact Subalgebra.algebraMap_mem _ _
    have hQ : ∀ Q, ψ Q ∈ Algebra.adjoin L (range u ∪ {(ψ Δ)⁻¹}) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ L K]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩))
    have htop : Algebra.adjoin L (range u ∪ {(ψ Δ)⁻¹}) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨Q, k, f, rfl⟩ := hgen x
      rw [mul_inv, ← inv_pow]
      refine Subalgebra.mul_mem _ (hQ Q) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) ?_)
      · exact Algebra.subset_adjoin (Or.inr rfl)
      · exact Algebra.adjoin_mono (s := ∅) (Set.empty_subset _)
          (by rw [Algebra.adjoin_empty]; exact hL f)
    have : Algebra.FiniteType L K :=
      ⟨Subalgebra.fg_def.mpr ⟨_, (Set.finite_range u).union (Set.finite_singleton _), htop⟩⟩
    have : Module.Finite L K := finite_of_finite_type_of_isJacobsonRing L K
    have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.of_finite L K
    have halg := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
    exact (algebraicIndependent_unique_type_iff.mpr w592256).isTranscendenceBasis_iff_isAlgebraic.mpr halg
  ·
    have hmem : ∀ Q, ψ Q ∈ IntermediateField.adjoin ℂ (range u) := by
      intro Q
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [← w835976, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Q, rfl⟩
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨Q, k, f, rfl⟩ := hgen x
    rw [Polynomial.aeval_algHom_apply]
    exact mul_mem (hmem Q) (inv_mem (mul_mem (pow_mem (hmem Δ) k) (hmem _)))

theorem w315320 : w498825 := by
  intro n I Δ w512847
  obtain ⟨i, hi⟩ := w029783 w512847
  set A := MvPolynomial (Fin n) ℂ ⧸ I
  set π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  set S : Submonoid A := Submonoid.powers (π Δ) ⊔
    (nonZeroDivisors (Polynomial ℂ)).map (Polynomial.aeval (π (X i)))
  have hS : ∀ s ∈ S, ∃ (k : ℕ) (f : Polynomial ℂ), f ≠ 0 ∧
      s = π (Δ ^ k * Polynomial.aeval (X i) f) := by
    intro s hs
    obtain ⟨y, ⟨k, rfl⟩, z, ⟨f, hf, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hs
    refine ⟨k, f, nonZeroDivisors.ne_zero hf, ?_⟩
    rw [map_mul, map_pow, Polynomial.aeval_algHom_apply]
  have w903681 : ∀ (k : ℕ) (f : Polynomial ℂ), f ≠ 0 → π (Δ ^ k * Polynomial.aeval (X i) f) ∈ S := by
    intro k f hf
    rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply]
    exact Submonoid.mul_mem _ (Submonoid.mem_sup_left ⟨k, rfl⟩)
      (Submonoid.mem_sup_right ⟨f, mem_nonZeroDivisors_of_ne_zero hf, rfl⟩)
  have hS0 : (0 : A) ∉ S := by
    intro h0
    obtain ⟨k, f, hf, hkf⟩ := hS 0 h0
    obtain ⟨ξ, ⟨hΔ, hI⟩, hξ⟩ := w060488 hi hf
    have hmem : Δ ^ k * Polynomial.aeval (X i) f ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp hkf.symm
    have := hI _ hmem
    rw [map_mul, map_pow, w792426] at this
    exact mul_ne_zero (pow_ne_zero _ hΔ) hξ this
  set B := Localization S
  have : Nontrivial B := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h' : algebraMap A B 0 = algebraMap A B 1 := by simpa using h
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S B).mp h'
    rw [mul_zero, mul_one] at hc
    exact hS0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  set ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B ⧸ m :=
    (Ideal.Quotient.mkₐ ℂ m).comp ((IsScalarTower.toAlgHom ℂ A B).comp π)
  have hψ : ∀ Q, ψ Q = Ideal.Quotient.mk m (algebraMap A B (π Q)) := fun Q => rfl
  have hunit : ∀ s ∈ S, Ideal.Quotient.mk m (algebraMap A B s) ≠ 0 := fun s hs =>
    ((IsLocalization.map_units B (⟨s, hs⟩ : S)).map (Ideal.Quotient.mk m)).ne_zero
  have w138786 : ∀ (k : ℕ) (f : Polynomial ℂ), f ≠ 0 → ψ (Δ ^ k * Polynomial.aeval (X i) f) ≠ 0 :=
    fun k f hf => hunit _ (w903681 k f hf)
  set u : Fin n → B ⧸ m := fun j => ψ (X j)
  have w835976 : ∀ Q, MvPolynomial.aeval u Q = ψ Q := by
    intro Q
    rw [MvPolynomial.aeval_unique ψ]
    rfl
  have ht : ∀ f : Polynomial ℂ, Polynomial.aeval (u i) f = ψ (Polynomial.aeval (X i) f) :=
    fun f => Polynomial.aeval_algHom_apply ψ (X i) f
  have hgen : ∀ x : B ⧸ m, ∃ (Q : MvPolynomial (Fin n) ℂ) (k : ℕ) (f : Polynomial ℂ),
      x = ψ Q * (ψ Δ ^ k * Polynomial.aeval (u i) f)⁻¹ := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S b
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨k, f, -, hs⟩ := hS s s.2
    refine ⟨Q, k, f, ?_⟩
    have hden : ψ Δ ^ k * Polynomial.aeval (u i) f =
        Ideal.Quotient.mk m (algebraMap A B s) := by
      rw [ht, ← map_pow, ← map_mul, hψ, ← hs]
    rw [hden, eq_mul_inv_iff_mul_eq₀ (hunit _ s.2), ← map_mul, IsLocalization.mk'_spec]
    rfl
  have w592256 : Transcendental ℂ (u i) := by
    rintro ⟨f, hf, h0⟩
    rw [ht] at h0
    have := w138786 0 f hf
    rw [pow_zero, one_mul] at this
    exact this h0
  obtain ⟨hbasis, htop⟩ := w062506 ψ Δ i w592256 hgen
  refine ⟨B ⧸ m, inferInstance, inferInstance, u, i, hbasis, htop, ?_, ?_⟩
  · rw [w835976]
    simpa using w138786 1 1 one_ne_zero
  · intro Q hQ
    have h0 : π Q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hQ
    rw [w835976, hψ, h0, map_zero, map_zero]

end w439130.w705092.Core
