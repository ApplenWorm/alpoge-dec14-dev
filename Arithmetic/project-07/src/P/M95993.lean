module
public import P.M35681

@[expose] public section

namespace w387988

open NumberField Polynomial

namespace w395741

section Cyclotomic

variable {F : Type} [Field F] [NumberField F]

theorem w256744 (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F) :
    ∃ P : Ideal (𝓞 F), P.IsPrime ∧ (p : 𝓞 F) ∈ P ∧ (p : 𝓞 F) ∉ P ^ 2 := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime w903077.ne_zero).mpr w903077).isMaximal (by simpa using w903077.ne_zero)
  obtain ⟨P, w044968, w953168⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hmem : (p : 𝓞 F) ∈ P := by
    have h1 : (p : ℤ) ∈ P.under ℤ := w953168.over ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at h1
    simpa using h1
  have hunr : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) w903077).mp hd P w044968.isPrime (by simpa using hmem)
  have he : (Ideal.span {(p : ℤ)}).ramificationIdx' P = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _
      (by simpa [Ideal.span_singleton_eq_bot] using w903077.ne_zero)]
    exact P.ramificationIdx_eq_one ℤ
  refine ⟨P, w044968.isPrime, hmem, fun hsq => ?_⟩
  have w428092 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≤ P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    simpa using hsq
  exact (Ideal.ramificationIdx'_ne_one_iff (w428092.trans (Ideal.pow_le_self two_ne_zero))).mpr w428092 he

theorem w815349 (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F) :
    Irreducible ((cyclotomic p F).comp (X + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hmem, hsq⟩ := w256744 p hp hd
  have w277155 : ((cyclotomic p ℤ).comp (X + 1)).Monic :=
    (cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by simp)
  set f : (𝓞 F)[X] := ((cyclotomic p ℤ).comp (X + 1)).map (Int.castRingHom (𝓞 F)) with hf
  have hmonic : f.Monic := w277155.map _
  have hE := cyclotomic_comp_X_add_one_isEisensteinAt p
  have w795580 : f.natDegree = ((cyclotomic p ℤ).comp (X + 1)).natDegree := w277155.natDegree_map _
  have hirr : Irreducible f := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro n hn
      rw [Polynomial.coe_lt_degree, w795580] at hn
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hE.mem hn)
      rw [hf, coeff_map, hc, map_mul]
      simpa using P.mul_mem_right _ hmem
    · rw [← natDegree_pos_iff_degree_pos, w795580, natDegree_comp, natDegree_cyclotomic,
        Nat.totient_prime hp]
      have := hp.two_le
      rw [show (X + 1 : ℤ[X]).natDegree = 1 by simp]
      omega
    · rw [hf, coeff_map, coeff_zero_eq_eval_zero, eval_comp]
      simpa [eval_one_cyclotomic_prime] using hsq
  have w523386 := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
  convert w523386 using 1
  rw [hf, Polynomial.map_map, Polynomial.map_comp]
  simp [map_cyclotomic]

theorem w691152 (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F)
    {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ p) {t : ℕ} (ht : t.Coprime p) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ ^ t := by
  have hirr := w815349 (F := F) p hp hd
  have hmonic : ((cyclotomic p F).comp (X + 1)).Monic :=
    (cyclotomic.monic p F).comp (monic_X_add_C 1) (by simp)
  have w432456 : ∀ y : AlgebraicClosure F, IsPrimitiveRoot y p →
      minpoly F (y - 1) = (cyclotomic p F).comp (X + 1) := by
    intro y hy
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
    rw [aeval_comp]
    simp only [map_add, aeval_X, map_one, sub_add_cancel]
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hy.isRoot_cyclotomic hp.pos)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure F)).mp
    ((w432456 _ (hζ.pow_of_coprime t ht)).trans (w432456 ζ hζ).symm)
  refine ⟨σ, ?_⟩
  have h : σ (ζ - 1) = ζ ^ t - 1 := hσ
  rw [map_sub, map_one] at h
  exact sub_left_injective h

end Cyclotomic

end w395741
end w387988
