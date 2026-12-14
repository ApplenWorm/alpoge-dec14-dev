module
public import P.M41776

@[expose] public section

noncomputable section
namespace w439130.V.v665907

private lemma w485836 {κ L : Type} [Field κ] [Field L] [Algebra κ L] {S : Set L}
    {x : L} (hx : x ∈ IntermediateField.adjoin κ S) : IsAlgebraic (Algebra.adjoin κ S) x := by
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : q = 0
  · subst h0
    rw [div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨q, hq⟩ : Algebra.adjoin κ S) * Polynomial.X -
      Polynomial.C (⟨r, hr⟩ : Algebra.adjoin κ S), ?_, ?_⟩
    · intro h
      have h1 : (Polynomial.C (⟨q, hq⟩ : Algebra.adjoin κ S) * Polynomial.X -
          Polynomial.C (⟨r, hr⟩ : Algebra.adjoin κ S)).coeff 1 =
          ⟨q, hq⟩ := by simp
      rw [h, Polynomial.coeff_zero] at h1
      exact h0 (by simpa using (congrArg Subtype.val h1).symm)
    · have h2 : q * (r / q) = r := by rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change q * (r / q) - r = 0
      rw [h2, sub_self]

private lemma w812399 {α : Type} {s : ℕ} (f : Fin s → α) (hf : Function.Injective f) :
    (Set.range f).encard = s := by
  classical
  have h1 : Set.range f = ((Finset.univ.image f : Finset α) : Set α) := by simp
  rw [h1, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hf]
  simp

theorem w661391 : w276880 := by
  intro κ L _ _ _ s t y ht hy hind
  classical
  have w005232 : Set.range y ⊆ (AlgebraicIndependent.matroid κ L).closure (Set.range t) := by
    have hK : ((IntermediateField.adjoin κ (Set.range t) : IntermediateField κ L) : Set L) ⊆
        (AlgebraicIndependent.matroid κ L).closure (Set.range t) := by
      intro x hx
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
      exact w485836 hx
    refine subset_trans ?_ (Matroid.closure_subset_closure_of_subset_closure hK)
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, ← IntermediateField.coe_toSubalgebra, Algebra.adjoin_eq,
      SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact hy i
  have hrk : (AlgebraicIndependent.matroid κ L).eRk (Set.range t) < s := by
    have hle : (AlgebraicIndependent.matroid κ L).eRk (Set.range t) ≤ (Set.range t).encard := by
      exact (AlgebraicIndependent.matroid κ L).eRk_le_encard _
    by_cases hinj : Function.Injective t
    · have w262127 : (Set.range t).encard = s := w812399 t hinj
      have w578199 : ¬ (AlgebraicIndependent.matroid κ L).Indep (Set.range t) := by
        rw [AlgebraicIndependent.matroid_indep_iff]
        intro h
        exact ht ((algebraicIndependent_subtype_range hinj).1 h)
      rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)] at w578199
      rw [← w262127]
      exact lt_of_le_of_ne hle w578199
    · have h1 : Set.range t = ((Finset.univ.image t : Finset L) : Set L) := by simp
      have h2 : (Finset.univ.image t).card < s := by
        have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin s))) (f := t)
        have h4 : (Finset.univ.image t).card ≠ (Finset.univ : Finset (Fin s)).card := by
          intro h
          exact hinj (by simpa [Set.injOn_univ] using Finset.card_image_iff.mp h)
        simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
        omega
      have h5 : (Set.range t).encard < s := by
        rw [h1, Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast h2
      exact lt_of_le_of_lt hle h5
  have w259650 : Function.Injective y := hind.injective
  have w380773 : (AlgebraicIndependent.matroid κ L).Indep (Set.range y) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_subtype_range w259650).2 hind
  have w911673 := w380773.encard_le_eRk_of_subset w005232
  rw [w812399 y w259650, Matroid.eRk_closure_eq] at w911673
  exact absurd (lt_of_le_of_lt w911673 hrk) (lt_irrefl _)

end w439130.V.v665907
