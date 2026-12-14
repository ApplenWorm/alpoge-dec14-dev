module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain

variable {F k : Type} [Field F] [NumberField F] [Field k] [Algebra F k]

variable (F) in
theorem w021177 [Algebra.IsAlgebraic F k] (T : Finset k) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S, ∀ V : ValuationSubring k,
      (∀ a : F, algebraMap F k a ∈ V ↔ l.valuation F a ≤ 1) → ∀ a ∈ T, a ∈ V := by
  classical
  have hint : ∀ a : k, IsIntegral F a := fun a => Algebra.IsIntegral.isIntegral a
  have hfin : (⋃ a ∈ T, ⋃ i ∈ Finset.range ((minpoly F a).natDegree + 1),
      HeightOneSpectrum.Support (𝓞 F) ((minpoly F a).coeff i)).Finite :=
    T.finite_toSet.biUnion fun a _ => (Finset.range _).finite_toSet.biUnion fun i _ =>
      HeightOneSpectrum.Support.finite (𝓞 F) _
  refine ⟨hfin.toFinset, fun l hl V hV a ha => ?_⟩
  have hc : ∀ i, algebraMap F k ((minpoly F a).coeff i) ∈ V := by
    intro i
    rw [hV]
    by_cases hi : i ≤ (minpoly F a).natDegree
    · refine not_lt.mp fun h => hl ?_
      rw [Set.Finite.mem_toFinset]
      exact Set.mem_biUnion ha (Set.mem_biUnion (by simp; omega) h)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), map_zero]
      exact zero_le
  have hlift : (minpoly F a).map (algebraMap F k) ∈ Polynomial.lifts (algebraMap V k) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift
    ((minpoly.monic (hint a)).map _)
  have hai : IsIntegral V a := by
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hai
  rw [← hy]
  exact y.2

variable (k) in
theorem w588420 (l : HeightOneSpectrum (𝓞 F)) :
    ∃ V : ValuationSubring k, ∀ a : F, algebraMap F k a ∈ V ↔ l.valuation F a ≤ 1 := by
  classical
  let O := (l.valuation F).valuationSubring
  let f : O →+* k := (algebraMap F k).comp O.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun a => ⟨fun ha => ?_, fun ha => hA ⟨a, ha⟩⟩⟩
  by_contra w573381
  have ha0 : a ≠ 0 := by rintro rfl; simp at w573381
  have hinv : a⁻¹ ∈ O := by
    change l.valuation F a⁻¹ ≤ 1
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp w573381))
  have hu : IsUnit (f.codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := (⟨algebraMap F k a, ha⟩ : A.toSubring)) (Subtype.ext ?_)
    change algebraMap F k a⁻¹ * algebraMap F k a = 1
    rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  obtain ⟨u, hu'⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hua : (u : F) = a := by
    have := congrArg Subtype.val hu'
    change a⁻¹ * (u : F) = 1 at this
    calc (u : F) = a * (a⁻¹ * u) := by rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      _ = a := by rw [this, mul_one]
  exact w573381 (hua ▸ u.2)

omit [NumberField F] [Algebra F k] in
theorem w179376 [IsAlgClosed k] (V : ValuationSubring k) :
    IsAlgClosed (IsLocalRing.ResidueField V) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  have hlift : p ∈ Polynomial.lifts (IsLocalRing.residue V) :=
    Polynomial.lifts_iff_coeff_lifts _ |>.mpr fun i => IsLocalRing.residue_surjective _
  obtain ⟨q, hq, w795580, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  have w190203 : (q.map (algebraMap V k)).degree ≠ 0 := by
    rw [hqm.degree_map, w795580]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ w190203
  have hxi : IsIntegral V x := ⟨q, hqm, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxi
  refine ⟨IsLocalRing.residue V y, ?_⟩
  have hy : q.eval y = 0 := by
    apply Subtype.val_injective
    change algebraMap V k _ = algebraMap V k 0
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    exact hx
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

end w439130.w250134
