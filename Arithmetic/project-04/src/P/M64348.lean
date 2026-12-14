import P.M56032

open Polynomial

namespace w439130.w772194.w367944

variable {A F K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field K] [Algebra A K] [Algebra F K] [IsScalarTower A F K]
  [FiniteDimensional F K]

theorem w071072 {c : F} (hc : c ≠ 0) (x : K) :
    minpoly F (c • x) = (minpoly F x).scaleRoots c :=
  IsIntegrallyClosed.minpoly_smul hc (IsIntegral.of_finite F x)

include F in
theorem w625460 {l g : A} (hl : Prime l) (hlg : ¬ l ∣ g) {i : ℕ} {u : K}
    (hw : IsIntegral A (algebraMap A K l ^ i * u)) (hg : IsIntegral A (algebraMap A K g * u)) :
    IsIntegral A u ∧ (minpoly A u).natDegree = (minpoly A (algebraMap A K l ^ i * u)).natDegree ∧
      ∀ r, (minpoly A u).coeff r * l ^ (i * ((minpoly A u).natDegree - r)) =
        (minpoly A (algebraMap A K l ^ i * u)).coeff r := by
  have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hlg (dvd_zero l)
  have w826719 : algebraMap A F l ≠ 0 := (map_ne_zero_iff _ hinj).2 hl.ne_zero
  have w295084 : algebraMap A F g ≠ 0 := (map_ne_zero_iff _ hinj).2 hg0
  have w631577 : algebraMap A K l ^ i * u = (algebraMap A F l) ^ i • u := by
    rw [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply]
  have hgu : algebraMap A K g * u = algebraMap A F g • u := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have w106157 : minpoly F (algebraMap A K l ^ i * u) =
      (minpoly F u).scaleRoots (algebraMap A F l ^ i) := by
    rw [w631577]
    exact w071072 (pow_ne_zero _ w826719) u
  have w676923 : minpoly F (algebraMap A K g * u) = (minpoly F u).scaleRoots (algebraMap A F g) := by
    rw [hgu]
    exact w071072 w295084 u
  have w351557 : ∀ r, algebraMap A F ((minpoly A (algebraMap A K l ^ i * u)).coeff r) =
      (minpoly F u).coeff r * algebraMap A F l ^ (i * ((minpoly F u).natDegree - r)) := by
    intro r
    rw [← coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' F hw, w106157, coeff_scaleRoots,
      ← pow_mul]
  have hcg : ∀ r, algebraMap A F ((minpoly A (algebraMap A K g * u)).coeff r) =
      (minpoly F u).coeff r * algebraMap A F g ^ ((minpoly F u).natDegree - r) := by
    intro r
    rw [← coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' F hg, w676923, coeff_scaleRoots]
  have hlift : ∀ r, (minpoly F u).coeff r ∈ Set.range (algebraMap A F) := by
    intro r
    have key : (minpoly A (algebraMap A K l ^ i * u)).coeff r * g ^ ((minpoly F u).natDegree - r) =
        (minpoly A (algebraMap A K g * u)).coeff r * l ^ (i * ((minpoly F u).natDegree - r)) := by
      apply hinj
      simp only [map_mul, map_pow, w351557, hcg]
      ring
    have hdvd : l ^ (i * ((minpoly F u).natDegree - r)) ∣
        (minpoly A (algebraMap A K l ^ i * u)).coeff r * g ^ ((minpoly F u).natDegree - r) :=
      ⟨_, by rw [key, mul_comm]⟩
    obtain ⟨c, hc⟩ := hl.pow_dvd_of_dvd_mul_right _ (fun h => hlg (hl.dvd_of_dvd_pow h)) hdvd
    refine ⟨c, ?_⟩
    have h1 := w351557 r
    rw [hc, map_mul, map_pow] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ w826719) (h1.trans (mul_comm _ _))
  obtain ⟨Q, hQ, -, w544475⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 hlift) (minpoly.monic (IsIntegral.of_finite F u))
  have hu : IsIntegral A u := by
    refine ⟨Q, w544475, ?_⟩
    have h0 := minpoly.aeval F u
    rw [← hQ, aeval_map_algebraMap] at h0
    rwa [aeval_def] at h0
  have w577635 := minpoly.isIntegrallyClosed_eq_field_fractions' F hu
  have hdu : (minpoly A u).natDegree = (minpoly F u).natDegree := by
    rw [w577635, natDegree_map_eq_of_injective hinj]
  have w959680 : (minpoly A (algebraMap A K l ^ i * u)).natDegree = (minpoly F u).natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, ← minpoly.isIntegrallyClosed_eq_field_fractions' F hw,
      w106157, natDegree_scaleRoots]
  refine ⟨hu, hdu.trans w959680.symm, fun r => ?_⟩
  apply hinj
  rw [map_mul, map_pow, hdu, w351557 r, ← coeff_map, ← w577635]

theorem w403850 {w : K} (hw : IsIntegral A w) :
    ∃ N : ℕ, Algebra.trace F K w = algebraMap A F ((N : A) * -(minpoly A w).nextCoeff) := by
  refine ⟨Module.finrank (IntermediateField.adjoin F {w}) K, ?_⟩
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, minpoly.isIntegrallyClosed_eq_field_fractions' F hw,
    nextCoeff_map (IsFractionRing.injective A F)]
  simp

omit [IsIntegrallyClosed A] in
theorem w326537 [Algebra.IsSeparable F K] :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → K) (Δ : A), Δ ≠ 0 ∧ (∀ a, IsIntegral A (b a)) ∧
      ∀ z : K, (∀ a, Algebra.trace F K (z * b a) ∈ (algebraMap A F).range) →
        IsIntegral A (algebraMap A K Δ * z) := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A F K
  let d := (Algebra.traceForm F K).dualBasis (traceForm_nondegenerate F K) b
  obtain ⟨y, hy, w590547⟩ := exists_integral_multiples A F (Finset.univ.image d)
  refine ⟨s, inferInstance, fun a => b a, y, hy, hb, fun z hz => ?_⟩
  have hz' : z = ∑ a, Algebra.trace F K (z * b a) • d a := by
    conv_lhs => rw [← d.sum_repr z]
    simp [d, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
  rw [hz', Finset.mul_sum]
  refine IsIntegral.sum _ fun a _ => ?_
  obtain ⟨t, ht⟩ := hz a
  have hda : IsIntegral A (algebraMap A K y * d a) := by
    simpa [Algebra.smul_def] using w590547 (d a) (by simp)
  rw [← ht, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_left_comm]
  exact isIntegral_algebraMap.mul hda

end w439130.w772194.w367944
