module

public import P.M42707
public import P.M67636

@[expose] public section

namespace w920300.v335278.w149180

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem w769615 [IsGalois K L] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) {y y' : Ideal (𝓞 L) × Gal(L/K)}
    (hy : y ∈ w856676 (L := L) v j) (hy' : y' ∈ w856676 (L := L) v j) (h1 : y.1 = y'.1) :
    (w561177 M v j y).ncard = (w561177 M v j y').ncard := by
  classical
  obtain ⟨hP, -, w627885⟩ := hy
  obtain ⟨-, -, w031290⟩ := hy'
  set i : Gal(L/K) := y.2⁻¹ * y'.2 with w358886
  have hi : i ∈ y.1.inertia Gal(L/K) := by
    haveI := hP
    exact (w216536 w627885).1 (by rw [h1]; exact w031290)
  let ℓ : Ideal (𝓞 M) → Gal(M/K) := fun Q =>
    if hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 then
      haveI := hQ.1
      Classical.choose (w099669 Q i (by rw [hQ.2]; exact hi))
    else 1
  have hℓ : ∀ Q : Ideal (𝓞 M), Q.IsPrime → Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 →
      ℓ Q ∈ Q.inertia Gal(M/K) ∧ v163401 L (ℓ Q) = i := by
    intro Q hQp w894379
    have hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := ⟨hQp, w894379⟩
    simp only [ℓ, dif_pos hQ]
    haveI := hQp
    exact Classical.choose_spec (w099669 Q i (by rw [hQ.2]; exact hi))
  apply Set.ncard_congr (fun x _ => (x.1, x.2 * ℓ x.1))
  · rintro ⟨Q, g⟩ ⟨⟨hQp, w715335, hg⟩, hres⟩
    have w894379 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := congrArg Prod.fst hres
    have hgr : v163401 L g = y.2 := congrArg Prod.snd hres
    obtain ⟨w660186, hri⟩ := hℓ Q hQp w894379
    haveI := hQp
    refine ⟨⟨hQp, w715335, ?_⟩, ?_⟩
    · exact (w216536 hg).2 (by rwa [inv_mul_cancel_left])
    · refine Prod.ext ?_ ?_
      · exact w894379.trans h1
      · change v163401 L (g * ℓ Q) = y'.2
        rw [map_mul, hgr, hri, w358886, mul_inv_cancel_left]
  · rintro ⟨Q, g⟩ ⟨Q', g'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_right_cancel h2
  · rintro ⟨Q, g'⟩ ⟨⟨hQp, w715335, hg'⟩, hres⟩
    have w894379 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := (congrArg Prod.fst hres).trans h1.symm
    have hgr : v163401 L g' = y'.2 := congrArg Prod.snd hres
    obtain ⟨w660186, hri⟩ := hℓ Q hQp w894379
    haveI := hQp
    refine ⟨(Q, g' * (ℓ Q)⁻¹), ⟨⟨hQp, w715335, ?_⟩, ?_⟩, ?_⟩
    · exact (w216536 hg').2 (by rw [inv_mul_cancel_left]; exact inv_mem w660186)
    · refine Prod.ext ?_ ?_
      · exact w894379
      · change v163401 L (g' * (ℓ Q)⁻¹) = y.2
        rw [map_mul, map_inv, hgr, hri, w358886]
        group
    · change (Q, g' * (ℓ Q)⁻¹ * ℓ Q) = (Q, g')
      rw [inv_mul_cancel_right]

end w920300.v335278.w149180
