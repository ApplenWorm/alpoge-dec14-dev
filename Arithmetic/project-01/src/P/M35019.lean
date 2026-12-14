import P.M98206
import P.M05632
import P.M58490
import P.M93614
import Mathlib

open Module
noncomputable section
namespace w495851

variable {k : Type} [Field k]

theorem w147542 {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra k R]
    [Algebra k S] (φ : R →ₐ[k] S) (h : Function.Surjective φ) (h' : ¬ Function.Injective φ) :
    Algebra.trdeg k S + 1 ≤ Algebra.trdeg k R := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k S
  choose l hl using h
  have hc : φ ∘ (fun i : s => l i) = ((↑) : s → S) := funext fun i => hl i
  have hx : AlgebraicIndependent k (fun i : s => l i) :=
    AlgebraicIndependent.of_comp φ (by rw [hc]; exact hs.1)
  obtain ⟨a, ha, ha0⟩ : ∃ a, φ a = 0 ∧ a ≠ 0 := by
    by_contra hn
    apply h'
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    exact hn ⟨a, ha, h0⟩
  have ht : Transcendental (Algebra.adjoin k (Set.range fun i : s => l i)) a := by
    intro w789970
    obtain ⟨r, hr, c, hc'⟩ := w789970.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha0)
    obtain ⟨r, hm⟩ := r
    have hm' := hm
    rw [Algebra.adjoin_range_eq_range_aeval] at hm'
    obtain ⟨p, hp⟩ := hm'
    have hp : MvPolynomial.aeval (fun i : s => l i) p = r := hp
    have hc' : r = a * c := hc'
    have h1 : φ r = 0 := by rw [hc', map_mul, ha, zero_mul]
    have h2 : MvPolynomial.aeval ((↑) : s → S) p = 0 := by
      rw [← h1, ← hp, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [hl]
    have h3 : p = 0 := (injective_iff_map_eq_zero _).1
      (algebraicIndependent_iff_injective_aeval.1 hs.1) p h2
    apply hr
    apply Subtype.ext
    show r = 0
    rw [← hp, h3, map_zero]
  have h4 := ((hx.option_iff_transcendental a).2 ht).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h4

theorem w258876 {R : Type} [CommRing R] [Algebra k R] {p q : Ideal R} [p.IsPrime] [q.IsPrime]
    (h : p < q) : Algebra.trdeg k (R ⧸ q) + 1 ≤ Algebra.trdeg k (R ⧸ p) := by
  refine w147542 (Ideal.Quotient.factorₐ k h.le) ?_ ?_
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  · intro hi
    obtain ⟨x, hq, hp⟩ := SetLike.exists_of_lt h
    apply hp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (injective_iff_map_eq_zero _).1 hi
    exact Ideal.Quotient.eq_zero_iff_mem.2 hq

theorem w283931 {σ : Type} [Fintype σ] {g : MvPolynomial σ k} (hg : Prime g) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ Ideal.span {g}) + 1 = Fintype.card σ := by
  classical
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg
  apply le_antisymm
  · have h := w147542 (Ideal.Quotient.mkₐ k (Ideal.span {g})) (Ideal.Quotient.mkₐ_surjective k _) (by
      intro hi
      apply hg.ne_zero
      apply (injective_iff_map_eq_zero _).1 hi
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self g))
    simpa using h
  · obtain ⟨i, hi⟩ : g.vars.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [MvPolynomial.vars_eq_empty_iff_eq_C] at h
      apply hg.not_isUnit
      rw [h]
      refine IsUnit.map _ (Ne.isUnit fun h0 => hg.ne_zero ?_)
      rw [h, h0, map_zero]
    have hx : AlgebraicIndependent k (fun j : {j // j ≠ i} =>
        Ideal.Quotient.mkₐ k (Ideal.span {g}) (MvPolynomial.X j.1)) := by
      rw [algebraicIndependent_iff]
      intro p hp
      have h1 : Ideal.Quotient.mkₐ k (Ideal.span {g}) (MvPolynomial.rename Subtype.val p) = 0 := by
        rw [← hp, ← AlgHom.comp_apply]
        congr 1
        ext j
        simp
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      by_contra h0
      have h2 : MvPolynomial.rename (Subtype.val : {j // j ≠ i} → σ) p ≠ 0 := fun h =>
        h0 ((injective_iff_map_eq_zero _).1
          (MvPolynomial.rename_injective _ Subtype.val_injective) p h)
      have h3 : i ∈ (MvPolynomial.rename (Subtype.val : {j // j ≠ i} → σ) p).vars := by
        rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hi ⊢
        rw [hc] at h2 ⊢
        rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)]
        omega
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ h3
      exact j.2 hj
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : (Fintype.card σ : Cardinal) = Cardinal.mk {j // j ≠ i} + 1 := by
      rw [← Cardinal.mk_option, ← Cardinal.mk_fintype]
      exact (Equiv.optionSubtypeNe i).symm.cardinal_eq
    rw [h5]
    gcongr

theorem w162835 {σ : Type} [Fintype σ] (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (h0 : p ≠ ⊥) (h : (Fintype.card σ : Cardinal) ≤ Algebra.trdeg k (MvPolynomial σ k ⧸ p) + 1) :
    ∃ g, Prime g ∧ p = Ideal.span {g} := by
  obtain ⟨g, hgp, hg⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p.IsPrime) h0
  refine ⟨g, hg, ?_⟩
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg
  have hle : Ideal.span {g} ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hgp
  by_contra w713276
  have h1 := w258876 (k := k) (lt_of_le_of_ne hle (Ne.symm w713276))
  have h2 := w283931 hg
  have h3 : Algebra.trdeg k (MvPolynomial σ k ⧸ Ideal.span {g}) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 h3
  rw [← h2, hm] at h
  rw [hm] at h1
  have h4 := h.trans h1
  norm_cast at h4
  omega

end w495851

end
