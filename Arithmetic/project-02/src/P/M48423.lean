module
public import P.M48503
public import P.M16696

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w215854

theorem v450144 {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
    [Algebra k Ω] [IsScalarTower k K Ω]
    (halg : ∀ c : K, IsAlgebraic k c → c ∈ Set.range (algebraMap k K)) {α : Ω} (hα : IsIntegral k α)
    (c : ℕ → K) (h0 : ∑ i ∈ Finset.range (minpoly k α).natDegree, algebraMap K Ω (c i) * α ^ i = 0) :
    ∀ i < (minpoly k α).natDegree, c i = 0 := by
  classical
  set n := (minpoly k α).natDegree
  let R : Polynomial K := ∑ i ∈ Finset.range n, Polynomial.monomial i (c i)
  have w797648 : ∀ i, R.coeff i = if i < n then c i else 0 := by
    intro i
    simp only [R, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range n) i c]
    simp [Finset.mem_range]
  have w221876 : Polynomial.aeval α R = 0 := by
    simpa [R, map_sum, Polynomial.aeval_monomial] using h0
  by_contra w713276
  push_neg at w713276
  obtain ⟨i, hi, hci⟩ := w713276
  have w941112 : R ≠ 0 := fun h => hci (by
    have := w797648 i
    rw [h, Polynomial.coeff_zero, if_pos hi] at this
    exact this.symm)
  have w914978 : R.natDegree < n := by
    rw [Polynomial.natDegree_lt_iff_degree_lt w941112, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [w797648, if_neg (by omega)]
  have w500163 : IsIntegral K α := hα.tower_top
  have hdvd := minpoly.dvd_map_of_isScalarTower k K α
  obtain ⟨g, hg⟩ := Polynomial.mem_lifts _ |>.1 ((Polynomial.lifts_iff_coeff_lifts (minpoly K α)).2 fun m =>
    halg _ (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hα) (minpoly.monic w500163) hdvd m).isAlgebraic)
  have hg0 : Polynomial.aeval α g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, hg, minpoly.aeval]
  have hgne : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hg
    exact minpoly.ne_zero w500163 hg.symm
  have h1 : n ≤ g.natDegree := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k α hgne hg0)
  have h2 : g.natDegree = (minpoly K α).natDegree := by
    rw [← hg, Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective]
  have h3 : (minpoly K α).natDegree ≤ R.natDegree :=
    Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K α w941112 w221876)
  omega

theorem w258138 {k E σ : Type} [Field k] [Field E] [Algebra k E] {α : E} (hα : IsIntegral k α)
    (q : MvPolynomial σ E) (hq : ∀ d, q.coeff d ∈ IntermediateField.adjoin k {α}) :
    ∃ Q : ℕ → MvPolynomial σ k, (∀ i, (Q i).support ⊆ q.support) ∧
      q = ∑ i ∈ Finset.range (minpoly k α).natDegree, C (α ^ i) * map (algebraMap k E) (Q i) := by
  classical
  have w724196 : ∀ d, ∃ h : Polynomial k, Polynomial.aeval α h = q.coeff d := by
    intro d
    have hd := hq d
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨h, hh⟩ := hd
    exact ⟨h, hh⟩
  choose h hh using w724196
  let Q : ℕ → MvPolynomial σ k := fun i => ∑ d ∈ q.support, monomial d ((h d %ₘ minpoly k α).coeff i)
  have w894379 : ∀ i d, (Q i).coeff d = if d ∈ q.support then (h d %ₘ minpoly k α).coeff i else 0 := by
    intro i d
    simp only [Q, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' q.support d _
  refine ⟨Q, fun i d hd => ?_, ?_⟩
  · rw [mem_support_iff, w894379] at hd
    by_contra hds
    exact hd (if_neg hds)
  · ext d
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, w894379]
    by_cases hds : d ∈ q.support
    · simp only [if_pos hds]
      rw [← hh d, ← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval k α),
        Polynomial.aeval_eq_sum_range'
          (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic hα) (minpoly.ne_one k α))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
    · simp only [if_neg hds, map_zero, mul_zero, Finset.sum_const_zero]
      simpa using hds

end w215854

theorem w192698.w976134 (hC : w366495) (S : w192698) {K : Type} [Field K]
    [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.v079265 o ζ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.v294081 K₀), S.v129616 Z ∧ S.w213036 Z = Set.univ := by
  classical
  obtain ⟨w660186, hadj, w264725⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ζ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ζ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ζ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ζ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have w512697 : S.ω.w402805 o fun l => ι (ζ l) :=
    ⟨w660186.1, show ι (ζ o) = 1 by rw [w660186.2.1, map_one], fun i => by
      rw [w806713.v713420, w660186.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.v294081 K₁, P.v753664 fun l => ι (ζ l) :=
    w473788.v294081.w345183 S.homogeneous w512697.2.2 ⟨o, w660186.1, by rw [w512697.2.1]; exact one_ne_zero⟩
  have w608835 : S.v129616 P := by
    refine ⟨o, _, w512697, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.v294081 S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 hP (w473788.v294081.w627354 P)
    rw [hx, w806713.w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu),
      w806713.v713420, map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact w264725 S.E p q m hq h0
  obtain ⟨H, hH, w900837⟩ := w806713.w389023 S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.w213036 P, S.v089970 τ p ∈ S.w213036 P := by
    rw [hH]
    exact w900837
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => w806713.w019208 S hstab ι w660186 hadj hP hc
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance, P, w608835,
    Set.eq_univ_of_forall fun p => ?_⟩
  intro q e hq h0
  obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 hP (w473788.v294081.w627354 P)
  rw [hx, w806713.w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)] at h0
  have h2 : aeval (fun l => algebraMap K Ω (ζ l)) q = 0 := by
    have h := congrArg K₁.val h0
    rw [map_zero, ← w806713.v713420] at h
    exact h
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  let A : IntermediateField S.k S.E := IntermediateField.adjoin S.k (q.coeffs : Set S.E)
  haveI : FiniteDimensional S.k A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element S.k A
  have w097204 : IntermediateField.adjoin S.k {(α₀ : S.E)} = A := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congr_arg IntermediateField.lift hα₀
  have w372585 : IsIntegral S.k (α₀ : S.E) := Algebra.IsIntegral.isIntegral _
  have hcoeff : ∀ d, q.coeff d ∈ IntermediateField.adjoin S.k {(α₀ : S.E)} := by
    intro d
    rw [w097204]
    by_cases hd : q.coeff d = 0
    · rw [hd]
      exact A.zero_mem
    · exact IntermediateField.subset_adjoin _ _ (coeff_mem_coeffs d hd)
  obtain ⟨Q, hQs, hQ⟩ := w215854.w258138 w372585 q hcoeff
  have w261472 : ∀ i, (Q i).IsHomogeneous e := fun i d hd =>
    hq (mem_support_iff.1 (hQs i (mem_support_iff.2 hd)))
  have heval : ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (x : Fin (S.r + 1) → L), aeval x q = ∑ i ∈ Finset.range (minpoly S.k (α₀ : S.E)).natDegree,
        algebraMap S.E L ((α₀ : S.E) ^ i) * aeval x (Q i) := by
    intro L _ _ _ _ x
    conv_lhs => rw [hQ]
    simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap]
  have w479019 : ∀ i < (minpoly S.k (α₀ : S.E)).natDegree, aeval ζ (Q i) = 0 := by
    have w923161 : IsIntegral S.k (j α₀) := w372585.map j
    have w795580 : minpoly S.k (j α₀) = minpoly S.k (α₀ : S.E) := minpoly.algHom_eq j j.injective _
    have h3 := w215854.v450144 halg w923161 (fun i => aeval ζ (Q i)) (by
      rw [w795580, ← h2, heval Ω]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : aeval (fun l => algebraMap K Ω (ζ l)) (Q i) = algebraMap K Ω (aeval ζ (Q i)) :=
        w806713.v713420 (IsScalarTower.toAlgHom S.k K Ω) ζ (Q i)
      rw [mul_comm, e1, map_pow]
      rfl)
    rwa [w795580] at h3
  rw [heval S.E]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [w264725 S.E p (Q i) e (w261472 i) (w479019 i (Finset.mem_range.1 hi)), mul_zero]

end w387988.w430892
