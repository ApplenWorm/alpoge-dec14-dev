module
public import P.M98119

@[expose] public section

namespace w439130.V.w618655.w798481.w682428
open MvPolynomial

variable {ι κ : Type} [Finite ι]

theorem w945877 (f : κ → MvPolynomial ι ℤ)
    (h : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) :
    ∃ N, ∀ i, X i ^ N ∈ Ideal.span (Set.range fun k => map (Int.castRingHom ℚ) (f k)) := by
  have := Fintype.ofFinite ι
  have w062432 : ∀ i, X i ∈
      (Ideal.span (Set.range fun k => map (Int.castRingHom ℚ) (f k))).radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h x fun k => by
      have := (mem_zeroLocus_iff.1 hx) _ (Ideal.subset_span ⟨k, rfl⟩)
      rwa [← algebraMap_int_eq, aeval_map_algebraMap] at this
    simp [hx0]
  choose N hN using w062432
  refine ⟨∑ i, N i, fun i => ?_⟩
  rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
    (Finset.mem_univ i)), pow_add]
  exact Ideal.mul_mem_left _ _ (hN i)

theorem w420376 [Finite κ] {K : Type} [Field K] (f : κ → MvPolynomial ι K)
    {m N : ℕ}
    (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (hN : ∀ i, X i ^ N ∈ Ideal.span (Set.range f)) (i : ι) :
    IsIntegral (Algebra.adjoin K (Set.range f)) (X i : MvPolynomial ι K) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set A := Algebra.adjoin K (Set.range f)
  let S : Set (MvPolynomial ι K) := Set.range fun e : ι → Fin (N + m) =>
    monomial (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) 1
  let V : Submodule A (MvPolynomial ι K) := Submodule.span A S
  have hsum : ∀ p : MvPolynomial ι K, (∀ a ∈ p.support, monomial a (1 : K) ∈ V) → p ∈ V := by
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [show monomial a (p.coeff a) = p.coeff a • monomial a (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_of_tower_mem _ _ (hp a ha)
  have hmono : ∀ n, ∀ a : ι →₀ ℕ, a.degree = n → monomial a (1 : K) ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha
    by_cases w740289 : ∀ j, a j < N + m
    · refine Submodule.subset_span ⟨fun j => ⟨a j, w740289 j⟩, ?_⟩
      ext j
      simp
    push Not at w740289
    obtain ⟨j, hj⟩ := w740289
    have hmn : m ≤ n := ha ▸ (by omega : m ≤ a j).trans (Finsupp.le_degree j a)
    have hmem : monomial a (1 : K) ∈ Ideal.span (Set.range f) := by
      have : monomial a (1 : K) = monomial (a - Finsupp.single j N) 1 * X j ^ N := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
        exact Finsupp.single_le_iff.2 (by omega)
      rw [this]
      exact Ideal.mul_mem_left _ _ (hN j)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    have hhom : monomial a (1 : K) = ∑ k, homogeneousComponent (n - m) (c k) * f k := by
      rw [← w723360 c f hf hmn, hc,
        homogeneousComponent_eq_self (isHomogeneous_monomial _ ha)]
    rw [hhom]
    refine Submodule.sum_mem _ fun k _ => ?_
    have w715245 : f k ∈ A := Algebra.subset_adjoin ⟨k, rfl⟩
    have : homogeneousComponent (n - m) (c k) * f k =
        (⟨f k, w715245⟩ : A) • homogeneousComponent (n - m) (c k) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [this]
    refine Submodule.smul_mem _ _ (hsum _ fun b hb => ih (n - m) (by omega) b ?_)
    rw [support_homogeneousComponent] at hb
    exact (Finset.mem_filter.1 hb).2
  have htop : V = ⊤ := eq_top_iff.2 fun p _ => hsum p fun a _ => hmono _ a rfl
  have : Module.Finite A (MvPolynomial ι K) :=
    ⟨⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]; exact htop⟩⟩
  exact IsIntegral.of_finite A _

end w439130.V.w618655.w798481.w682428
