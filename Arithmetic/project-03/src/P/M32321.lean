module
public import P.M89174
public import P.M78151

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716.w039529.w060234
open NumberField IsDedekindDomain w150362

section w262670
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem w682140 (w' : HeightOneSpectrum (𝓞 L')) :
    ∃ w : HeightOneSpectrum (𝓞 L), w886516 w w' := by
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.under (𝓞 L), inferInstance, Ideal.under_ne_bot (𝓞 L) w'.ne_bot⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  refine ⟨w, fun c => ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver L' w w' c]
  exact pow_lt_one_iff
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

theorem w667350 {w : HeightOneSpectrum (𝓞 L)}
    {w' : HeightOneSpectrum (𝓞 L')} (h : w886516 w w') {c : L} (hc : w.valuation L c = 1) :
    w'.valuation L' (algebraMap L L' c) = 1 := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have w961853 : w'.valuation L' (algebraMap L L' c) ≠ 0 := by simpa using hc0
  refine le_antisymm ((w244033 h c).2 hc.le) ?_
  have hinv := (w244033 h c⁻¹).2 (by rw [map_inv₀, hc, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 w961853)).1 hinv

end w262670

theorem w907638 {L : Type} [Field L] [NumberField L] {c : L} (hc : c ≠ 0) :
    {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (R := 𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (R := 𝓞 L) c⁻¹)).subset fun w hw => ?_
  rcases lt_or_gt_of_ne hw with h | h
  · have h0 : w.valuation L c ≠ 0 := by simpa using hc
    refine Or.inr ?_
    show 1 < w.valuation L c⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h
  · exact Or.inl h

theorem w058301 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
    [Algebra L' K'] {n : ℕ} (u : Fin n → K) (j : L →+* L') (φ : K →+* K')
    (h : φ.comp (algebraMap L K) = (algebraMap L' K').comp j) :
    (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map j) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa using (RingHom.congr_fun h a).symm
  · intro i
    simp

end w439130.w611278.w681870.w217716.w039529.w060234

namespace w439130.w611278.w681870.w217716.w039529
open NumberField IsDedekindDomain w150362 w060234

public theorem v037842 : w060234 := by
  classical
  intro L K _ _ _ _ n u θ f A B D ι κ _ _ s e w802162 halg hadj w432456 hD hint
  choose p w527694 hps using fun i => hint i
  have hsurj : ∀ r : Algebra.adjoin L (Set.range u), ∃ Q : MvPolynomial (Fin n) L,
      MvPolynomial.aeval u Q = (r : K) := by
    intro r
    have hr : (r : K) ∈ (MvPolynomial.aeval (R := L) u).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact r.2
    obtain ⟨Q, hQ⟩ := hr
    exact ⟨Q, hQ⟩
  choose Q hQ using hsurj
  let w201609 : Finset L := f.support.biUnion fun i => (f.coeff i).coeffs
  let w450218 : Finset L := B.support.biUnion fun i => (B.coeff i).coeffs
  let w779472 : Finset L :=
    Finset.univ.biUnion fun i => (p i).support.biUnion fun k => (Q ((p i).coeff k)).coeffs
  let C : Finset L := w201609 ∪ w450218 ∪ D.coeffs ∪ Finset.univ.image e ∪ w779472
  have hfin : {w : HeightOneSpectrum (𝓞 L) | ∃ c ∈ C, c ≠ 0 ∧ w.valuation L c ≠ 1}.Finite := by
    have w181343 : {w : HeightOneSpectrum (𝓞 L) | ∃ c ∈ C, c ≠ 0 ∧ w.valuation L c ≠ 1} =
        ⋃ c ∈ C.filter (· ≠ 0), {w | w.valuation L c ≠ 1} := by
      ext w
      simp [and_assoc]
    rw [w181343]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun c hc =>
      w907638 (Finset.mem_filter.1 hc).2
  refine ⟨hfin.toFinset, ?_⟩
  intro L' K' _ _ _ _ j φ hc w' hw'
  letI : Algebra L L' := j.toAlgebra
  obtain ⟨w, hw⟩ := w682140 (L := L) w'
  have w313712 : ∀ c ∈ C, c ≠ 0 → w'.valuation L' (j c) = 1 := by
    intro c w772902 hc0
    refine w667350 hw ?_
    by_contra w713276
    exact hw' w (hfin.mem_toFinset.2 ⟨c, w772902, hc0, w713276⟩) hw
  have hle : ∀ c ∈ C, w'.valuation L' (j c) ≤ 1 := by
    intro c w772902
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (w313712 c w772902 hc0).le
  have w639332 : ∀ P : Polynomial (MvPolynomial (Fin n) L),
      (P.support.biUnion fun i => (P.coeff i).coeffs) ⊆ C →
        ∀ i d, w'.valuation L' (j ((P.coeff i).coeff d)) ≤ 1 := by
    intro P hP i d
    by_cases h : (P.coeff i).coeff d = 0
    · simp [h]
    · refine hle _ (hP (Finset.mem_biUnion.2 ⟨i, ?_, MvPolynomial.coeff_mem_coeffs _ h⟩))
      rw [Polynomial.mem_support_iff]
      rintro h'
      rw [h'] at h
      simp at h
  letI : Algebra K K' := φ.toAlgebra
  letI : Algebra L K' := (φ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := w115538.w994791 j hc
  have w291879 := w304846.w144675 (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L K K') (IsScalarTower.toAlgHom L L' K')) :=
    w304846.w950644 w291879 (Algebra.TensorProduct.productMap _ _).toRingHom
  have w633072 := w058301 u j φ hc.1
  refine ⟨(w158905 u w802162 hinj htop).1, ?_, ?_, w639332 f ?_,
    w639332 B ?_, ?_, ?_, ?_, ?_⟩
  · set E' := IntermediateField.adjoin L' (Set.range (φ ∘ u) ∪ {φ θ})
    have hle' : IntermediateField.adjoin L (Set.range u ∪ {θ}) ≤
        (E'.restrictScalars L).comap (IsScalarTower.toAlgHom L K K') := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | h)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact hle' (hadj ▸ IntermediateField.mem_top : x ∈ IntermediateField.adjoin L (Set.range u ∪ {θ}))
  · rw [Polynomial.eval₂_map, w633072, ← Polynomial.hom_eval₂, w432456, map_zero]
  · intro x hx; simp only [C, w201609, Finset.mem_union]; tauto
  · intro x hx; simp only [C, w450218, Finset.mem_union]; tauto
  · intro d
    by_cases h : D.coeff d = 0
    · simp [h]
    · exact hle _ (by simp only [C, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr
        (MvPolynomial.coeff_mem_coeffs _ h))))
  · obtain ⟨d, hd⟩ := (MvPolynomial.ne_zero_iff).1 hD
    exact ⟨d, w313712 _ (by simp only [C, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr
      (MvPolynomial.coeff_mem_coeffs _ hd)))) hd⟩
  · intro k
    exact hle _ (by simp only [C, Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _
      (Finset.mem_univ k))))
  · intro O w741284 i
    have hmem : ∀ k, φ ((p i).coeff k : K) ∈ O := by
      intro k
      by_cases hk : k ∈ (p i).support
      · rw [← hQ ((p i).coeff k)]
        have h1 := RingHom.congr_fun w633072 (Q ((p i).coeff k))
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
        rw [← h1, w741284]
        intro d
        rw [MvPolynomial.coeff_map]
        by_cases hd : (Q ((p i).coeff k)).coeff d = 0
        · simp [hd]
        · refine hle _ ?_
          simp only [C, w779472, Finset.mem_union]
          exact Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2
            ⟨k, hk, MvPolynomial.coeff_mem_coeffs _ hd⟩⟩)
      · rw [Polynomial.notMem_support_iff.1 hk]
        simp
    let P' : Polynomial K' := (p i).map (φ.comp (algebraMap (Algebra.adjoin L (Set.range u)) K))
    have hlifts : P' ∈ Polynomial.lifts (algebraMap O K') := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hmem k⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts ((w527694 i).map _)
    have hI : IsIntegral O (φ (s i)) := by
      refine ⟨q, hqm, ?_⟩
      rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.hom_eval₂, hps i, map_zero]
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K')).1 hI
    rw [← hy]
    exact y.2

end w439130.w611278.w681870.w217716.w039529
