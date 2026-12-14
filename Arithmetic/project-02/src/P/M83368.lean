import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

private theorem w604185 (g : ℕ) (A : Subalgebra ℂ ℂ[X])
    (hg : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g) (t : ℂ) (G : Finset ℕ)
    (hG : ∀ i ∈ G, ∀ y ∈ A, y ≠ 0 → y.rootMultiplicity t ≠ i) : G.card ≤ g := by
  have hli : LinearIndependent ℂ fun i : G => (Subalgebra.toSubmodule A).mkQ ((X - C t) ^ i.1) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    simp only [← map_smul, ← map_sum] at hc
    replace hc : (∑ i : G, c i • (X - C t) ^ i.1) ∈ A := (Submodule.Quotient.mk_eq_zero _).1 hc
    have hw : (∑ i : G, c i • (X - C t) ^ i.1).comp (X + C t) = ∑ i : G, monomial i.1 (c i) := by
      simp [sum_comp, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    have w734129 : ∀ n, (∑ i : G, monomial i.1 (c i)).coeff n = if h : n ∈ G then c ⟨n, h⟩ else 0 := fun n => by
      rw [finsetSum_coeff]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨n, h⟩, coeff_monomial_same]
        · exact fun j _ hj => coeff_monomial_of_ne _ fun e => hj (Subtype.ext e.symm)
        · simp
      · exact Finset.sum_eq_zero fun j _ => coeff_monomial_of_ne _ fun e => h (e ▸ j.2)
    by_contra w713276
    have hw0 : (∑ i : G, monomial i.1 (c i)) ≠ 0 := fun e => w713276 (by
      have h := w734129 i
      rwa [e, coeff_zero, dite_eq_left i.2, eq_comm] at h)
    have hy0 : (∑ i : G, c i • (X - C t) ^ i.1) ≠ 0 := fun e => hw0 (by rw [← hw, e, zero_comp])
    have hm := mem_support_iff.1 (natTrailingDegree_mem_support_of_nonzero hw0)
    rw [w734129] at hm
    refine hG _ (by_contra fun h => hm (dite_eq_right h)) _ hc hy0 ?_
    rw [rootMultiplicity_eq_natTrailingDegree, hw]
  have h := hli.cardinal_le_rank
  rw [hg, Cardinal.mk_coe_finset] at h
  exact_mod_cast h

theorem w338951 (g : ℕ) (A : Subalgebra ℂ ℂ[X])
    (hg : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g) (t : ℂ) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ y ∈ A, y ≠ 0 ∧ y.rootMultiplicity t = j := by
  classical
  by_contra w713276
  set G := (Finset.range (j + 1)).filter fun i => ∀ y ∈ A, y ≠ 0 → y.rootMultiplicity t ≠ i with hG
  have hc : G.card ≤ g := w604185 g A hg t G fun i hi => (Finset.mem_filter.1 hi).2
  have hsub : Finset.range (j + 1) ⊆ G ∪ G.image (j - ·) := fun i hi => by
    have hij := Finset.mem_range.1 hi
    by_contra h
    simp only [hG, Finset.mem_union, Finset.mem_image, Finset.mem_filter, not_or, not_exists, not_and] at h
    have h1 := h.1 hi
    have h2 : ¬ ∀ y ∈ A, y ≠ 0 → y.rootMultiplicity t ≠ j - i := fun h' =>
      h.2 (j - i) ⟨Finset.mem_range.2 (by omega), h'⟩ (by omega)
    push Not at h1 h2
    obtain ⟨y, hy, hy0, hyi⟩ := h1
    obtain ⟨z, hz, w333658, hzi⟩ := h2
    exact w713276 ⟨y * z, A.mul_mem hy hz, mul_ne_zero hy0 w333658, by
      rw [rootMultiplicity_mul (mul_ne_zero hy0 w333658)]; omega⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (G.image (j - ·)).card ≤ G.card := Finset.card_image_le
  rw [Finset.card_range] at h1
  omega

end w439130.w705092.w742786
