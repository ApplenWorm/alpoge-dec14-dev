import P.M83051

namespace w439130.w902588

open scoped Classical

private theorem w735320 {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have w713276 : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal w713276
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem w469954 : w676170 := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (w877358.w906786 (w735320 (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, w959584, w523364⟩ := SetLike.not_le_iff_exists.mp hle
  have w055743 : b ≠ 0 := fun h => w523364 (h ▸ P.R.zero_mem)
  have hPb : P.v121985 b < 0 := by
    have h1 : ¬ P.v494659 0 b := fun h => w523364 ((hR k F P b).mpr h)
    unfold w877358.v494659 at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.v121985 b := ((hR k F Q b).mp w959584).resolve_left w055743
  refine ⟨b⁻¹, inv_ne_zero w055743, ?_, ?_⟩
  · rw [P.w926864 hM w055743]
    omega
  · rw [Q.w926864 hM w055743]
    omega

end w439130.w902588
