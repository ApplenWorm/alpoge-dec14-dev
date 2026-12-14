module
public import P.M44629
public import P.M83540

@[expose] public section

noncomputable section
namespace w387988.w530595.v801307
open Polynomial w387988.w530595.w957346

theorem w123524 : w957346 := by
  intro k _ _ n P H _ hP w773064 hH w767865 w691000
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := w528331 φ H with w281082
  have w736210 : G ≠ 0 := fun h => hφ (by rw [← w036902, ← w281082, h]; simp)
  have w944467 : G.natDegree ≤ H.natDegree := w538538 φ H
  have w568790 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (w169571 φ H i).trans (w691000 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h w736210
    omega
  have key := w439130.w979832.w569116.w461436 (2 * n) P G hP hdvd (w501002 w773064.1 w773064.2)
    (w501002 (by have := w773064.1; omega) w568790)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨w922698, hz2⟩
    refine ⟨w922698, ?_⟩
    simp only [w281082, w030162 φ H w691000, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end w387988.w530595.v801307
