import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w388593

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w316870 {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem v639631 {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← w316870 h, aeval_algHom_apply, (w316870 h _).2 ⟨i, rfl⟩, map_zero]

theorem v259755 [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (v639631 h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (v639631 h σ i).choose_spec
  have hadj : Algebra.adjoin F (Set.range β) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
  have hinj : Function.Injective φ := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro _ ⟨i, rfl⟩
    change σ (β i) = τ (β i)
    rw [hφ, hφ, hστ]
  calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Fin d → Fin d) := Nat.card_le_card_of_injective φ hinj
    _ = d ^ d := by simp


section
variable [NumberField F] [NumberField K]

theorem w075752 (w903181 : w920195) (good : w728011) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (w713276 : f ≠ 0) (hIs : w905247 f β) (hinj : Function.Injective β) :
    w079489 β ⊆ v834982 K {w : FinitePlace F | ¬ w966096 f w} := by
  intro v w573381
  obtain ⟨i, j, a, b, hij, hlt⟩ := w573381
  by_contra w651042
  have hvu : v ∈ v834982 K (Set.univ : Set (FinitePlace F)) := by
    rw [(w903181.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have w316762 : w966096 f w := by
    by_contra hg
    exact w651042 ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β w713276 hIs hinj).2 w w316762
  have hv' : v ∈ v834982 K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l w794563
    have h1 := (hce v hv' k).2 l w794563
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem w595605 (good : w728011) (w420304 : w522663) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (w713276 : f ≠ 0) (hIs : w905247 f β) (hinj : Function.Injective β)
    (w428092 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ w966096 f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have w316762 : w966096 f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β w713276 hIs hinj).2 w w316762
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply w420304 F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := v639631 w428092 σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v w573381 i
    refine ⟨(hab v w573381 i).1, fun j hij => ?_⟩
    have := (hab v w573381 i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem w057682 (w903181 : w920195) (w771921 : w754696) (good : w728011)
    (w420304 : w522663) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        w266979 y ≤ (1 + ε) * (w563039 (w079489 y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (w428092 : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    w266979 β / finrank F K ≤ (1 + ε) * (w563039 {w : FinitePlace F | ¬ w966096 f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have w295639 : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), w428092]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have w713276 : f ≠ 0 := w295639.ne_zero
  have hIs : w905247 f β := by
    unfold w905247
    rw [w295639.leadingCoeff, map_one, C_1, one_mul, w428092]
  obtain ⟨hfin, -⟩ := good F K d f β w713276 hIs hinj
  have w795580 := v259755 w428092 htop
  have w125541 : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [w125541]; exact Nat.mul_le_mul hF w795580) β hinj
  have h2 : w563039 (w079489 β) ≤ w563039 (v834982 K {w : FinitePlace F | ¬ w966096 f w}) :=
    (w903181.1 K _ _).2 ((w903181.2.2.1 F K).2.1 _ hfin) (w075752 w903181 good w713276 hIs hinj)
  have h3 := w771921 F K _ hfin (fun w hw => w595605 good w420304 w713276 hIs hinj w428092 htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have w555781 : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have w701380 : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast w795580)
  have w617340 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [w125541]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul w617340 w701380 w555781 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have w694113 : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have w033666 := le_abs_self B'
  have w574061 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have w727708 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end w388593

theorem w388593 : w023126 := by
  intro w855606 w341614 w770440 w926297 w444168 w240673 d r ε hε
  obtain ⟨B', hB'⟩ := w240673 d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have w728137 : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact w728137.ne_zero hf.symm
  have w432456 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (w432456 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have w779935 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have w543707 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [w543707]; exact separable_prod_X_sub_C_iff.2 w779935))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← w432456]
  have w137697 := w388593.w057682 w341614 w770440 w926297 w444168 hε hB' hF f β w779935 w543707 htop
  have hh : w266979 α = finrank K E * w266979 β := by
    unfold w266979
    rw [← w855606 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact w137697

end w439130.w705092.v746865
