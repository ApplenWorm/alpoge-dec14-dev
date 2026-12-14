module
public import P.M88427
public import P.M79074

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module

private lemma w550312 (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : w699876 := w905712 (w325658
    (w614554 w406194 w151096
      w066754 w808258))
  have w789689 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have w462863 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw w713276 hnot =>
    hS w hw w713276 (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, w713276⟩))
  have key := h F L (S.filter (· ≠ ⊥)) w789689 w462863
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have w125541 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have w418463 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have w862032 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have w653175 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, w125541]
    push_cast
    ring
  have w341834 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [w653175, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have w555781 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [w862032] at key
  push_cast at key
  rw [w341834, w862032]
  push_cast
  have w310489 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast w418463
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have w354342 : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [w354342]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left w555781 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem w347958 : w960567.w554056 := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + w960567.w281536 D
  rw [w960567.w281536]
  obtain ⟨L', w734074, _, w237745, hstab, hfix⟩ := w170414 K L hKL
  have : NumberField L' := { }
  have w788602 : K ≤ L' := hKL.trans w734074
  obtain ⟨T, hT, w555678⟩ := w605441 K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion w788602).toRingHom.toAlgebra
  have : IsGalois K L' := w267302 K L' w788602 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have w541066 : 0 < finrank ℚ K := Module.finrank_pos
  have w750715 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ w541066
    exact h1.trans (w237745.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw w713276 hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, w713276⟩
    have w651042 : v ∉ S := fun w573381 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ w573381, rfl⟩)
    have w674706 : v ∉ T := fun w573381 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ w573381, rfl⟩)
    have w889214 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => w674706 (hT v h)
    exact w285227 K L' w788602 hstab v (hfix v (hS v w651042 w889214))
  have key := w550312 D.factorial K L' w750715 ((S ∪ T).image (·.asIdeal)) hunr
  have w222481 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have w211822 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion w734074).toRingHom.toAlgebra
    exact w556507 L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast w541066
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (w222481.trans w211822) (by positivity)
  have w683248 : w235342 K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [w235342]
    field_simp
    ring
  linarith

end w439130.w611278
