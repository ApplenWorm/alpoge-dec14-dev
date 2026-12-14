module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Adjoin.Polynomial
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

noncomputable section
namespace w387988.w430892.w806713

open Polynomial

private theorem w119338 {k E K Ω : Type} [Field k] [Field E] [Algebra k E] [Field K] [Algebra k K]
    [Field Ω] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (ι : K →ₐ[k] Ω)
    (halg : ∀ c : K, IsAlgebraic k c → c ∈ Set.range (algebraMap k K)) {θ : E} (hθ : IsIntegral k θ)
    {h : K[X]} (w795580 : h.degree < (minpoly k θ).natDegree)
    (h0 : h.eval₂ (ι : K →+* Ω) (algebraMap E Ω θ) = 0) : h = 0 := by
  classical
  by_contra w713276
  have hμm : (minpoly k θ).Monic := minpoly.monic hθ
  have w276787 : (minpoly k θ).map (algebraMap k K) ≠ 0 := (hμm.map _).ne_zero
  have w450361 : ((minpoly k θ).map (algebraMap k K)).eval₂ (ι : K →+* Ω) (algebraMap E Ω θ) = 0 := by
    rw [eval₂_map, AlgHom.comp_algebraMap, ← aeval_def, aeval_algebraMap_apply, minpoly.aeval, map_zero]
  set g := gcd h ((minpoly k θ).map (algebraMap k K))
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right w276787
  have hgm : g.Monic := by
    have := Polynomial.monic_normalize hg0
    rwa [normalize_gcd] at this
  have hgu : ¬ IsUnit g := by
    intro hu
    obtain ⟨a, b, hab⟩ := isRelPrime_iff_isCoprime.1 (gcd_isUnit_iff_isRelPrime.1 hu)
    have := congrArg (eval₂RingHom (ι : K →+* Ω) (algebraMap E Ω θ)) hab
    simp only [map_add, map_mul, coe_eval₂RingHom, h0, w450361, mul_zero, add_zero, map_one] at this
    exact zero_ne_one this
  have hgd : g ∣ (minpoly k θ).map (algebraMap k K) := gcd_dvd_right _ _
  have hlift : g ∈ lifts (algebraMap k K) := (lifts_iff_coeff_lifts g).2 fun i =>
    halg _ (isIntegral_coeff_of_dvd (minpoly k θ) g hμm hgm hgd i).isAlgebraic
  obtain ⟨g₀, hg₀, -, w501184⟩ := lifts_and_natDegree_eq_and_monic hlift hgm
  have hdvd : g₀ ∣ minpoly k θ :=
    (map_dvd_map (algebraMap k K) (algebraMap k K).injective w501184).1 (hg₀ ▸ hgd)
  obtain ⟨q, hq⟩ := hdvd
  rcases (minpoly.irreducible hθ).isUnit_or_isUnit hq with hu | hu
  · exact hgu (hg₀ ▸ hu.map (mapRingHom (algebraMap k K)))
  · have w375690 : g.degree ≤ h.degree := degree_le_of_dvd (gcd_dvd_left _ _) w713276
    have w110546 : (minpoly k θ).degree = g₀.degree := by
      rw [hq, degree_mul, degree_eq_zero_of_isUnit hu, add_zero]
    have w469865 : g.degree = g₀.degree := by
      rw [← hg₀, degree_map]
    rw [← degree_eq_natDegree (minpoly.ne_zero hθ), w110546, ← w469865] at w795580
    exact absurd (w375690.trans_lt w795580) (lt_irrefl _)

theorem w339132 {k E K Ω : Type} [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosure k E]
    [Field K] [Algebra k K] [Field Ω] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (ι : K →ₐ[k] Ω)
    (halg : ∀ c : K, IsAlgebraic k c → c ∈ Set.range (algebraMap k K)) {n : Type} (y : n → K) {f : K}
    (hf : ι f ∈ Algebra.adjoin E (Set.range fun j => ι (y j))) : f ∈ Algebra.adjoin k (Set.range y) := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨p, hp⟩ := hf
  have hint : ∀ x : E, IsIntegral k x := fun x => Algebra.IsIntegral.isIntegral x
  let T : Finset E := p.support.image fun m => p.coeff m
  let F₀ := IntermediateField.adjoin k (T : Set E)
  haveI : FiniteDimensional k F₀ := IntermediateField.finiteDimensional_adjoin fun x _ => hint x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k F₀
  have hθ := hint (α : E)
  have hT : ∀ m, ∃ q : k[X], q.degree < (minpoly k (α : E)).natDegree ∧ aeval (α : E) q = p.coeff m := by
    intro m
    have hmem : p.coeff m ∈ IntermediateField.adjoin k {(α : E)} := by
      by_cases hm : m ∈ p.support
      · have h1 : p.coeff m ∈ F₀ :=
          IntermediateField.subset_adjoin k _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hm))
        have h2 : (⟨p.coeff m, h1⟩ : F₀) ∈ IntermediateField.adjoin k {α} := hα ▸ IntermediateField.mem_top
        have h3 : p.coeff m ∈ (IntermediateField.adjoin k {α}).map F₀.val := ⟨_, h2, rfl⟩
        rwa [IntermediateField.adjoin_map, Set.image_singleton] at h3
      · rw [MvPolynomial.notMem_support_iff.1 hm]
        exact zero_mem _
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q %ₘ minpoly k (α : E), ?_, ?_⟩
    · rw [← degree_eq_natDegree (minpoly.ne_zero hθ)]
      exact degree_modByMonic_lt _ (minpoly.monic hθ)
    · rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval k _)]
      exact hq
  choose q w577688 hq using hT
  let mon : (n →₀ ℕ) → K := fun m => ∏ i ∈ m.support, y i ^ m i
  let h : K[X] := ∑ m ∈ p.support, C (mon m) * (q m).map (algebraMap k K) - C f
  have hd : 0 < (minpoly k (α : E)).natDegree := minpoly.natDegree_pos hθ
  have w795580 : h.degree < (minpoly k (α : E)).natDegree := by
    rw [← mem_degreeLT]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun m _ => ?_) ?_
    · rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ ?_
      rw [mem_degreeLT]
      exact (degree_map_le).trans_lt (w577688 m)
    · rw [mem_degreeLT]
      exact (degree_C_le).trans_lt (by exact_mod_cast hd)
  have w000881 : h.eval₂ (ι : K →+* Ω) (algebraMap E Ω (α : E)) = 0 := by
    have hp' : MvPolynomial.aeval (fun j => ι (y j)) p = ι f := hp
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hp'
    simp only [h, mon, eval₂_sub, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_finset_prod, eval₂_pow, eval₂_map, AlgHom.comp_algebraMap,
      ← aeval_def, aeval_algebraMap_apply, hq, map_prod, map_pow, AlgHom.coe_toRingHom]
    rw [← hp', sub_eq_zero]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have h0 := w119338 ι halg hθ w795580 w000881
  have hc := congrArg (fun r : K[X] => r.coeff 0) h0
  simp only [h, coeff_sub, finset_sum_coeff, coeff_C_mul, coeff_map, coeff_C_zero, coeff_zero, sub_eq_zero] at hc
  rw [← hc]
  refine Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

end w387988.w430892.w806713
