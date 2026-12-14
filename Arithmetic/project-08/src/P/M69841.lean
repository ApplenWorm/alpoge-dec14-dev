module
public import P.M23286

@[expose] public section

namespace w387988.w623502

open Complex

theorem w825260 : w344608 := by
  intro N B w274997 w364377 S hRS hN
  obtain ⟨T, hTS, w216720, hl | ⟨c, r, hc⟩⟩ := w274997 S hRS (lt_of_le_of_lt (by norm_cast; omega) hN)
  · exact ⟨T, hTS, Or.inl ⟨hl, w216720⟩⟩
  have hB : (B : ℕ∞) < T.encard := by
    by_contra! w703352
    have : S.encard ≤ ((N + B + 4 : ℕ) : ℕ∞) := by
      calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
        _ ≤ 4 + B := add_le_add w216720 w703352
        _ ≤ _ := by norm_cast; omega
    exact (lt_of_lt_of_le hN this).false
  let e := orthonormalBasisOneI.repr.symm
  have hR : w209991 (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hRS p hp q hq
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  have hcos : EuclideanGeometry.Cospherical (e '' T) := by
    refine ⟨e c, r, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [e.dist_map]
    exact hc p hp
  obtain ⟨T', -, w237366, c', r', hc'⟩ :=
    w364377 (e '' S) (e '' T) hR (Set.image_mono hTS) (e.injective.encard_image T ▸ hB) hcos
  refine ⟨S ∩ e ⁻¹' T', Set.inter_subset_left, Or.inr ⟨⟨e.symm c', r', fun p hp ↦ ?_⟩, ?_⟩⟩
  · rw [← e.dist_map, e.apply_symm_apply]
    exact hc' (e p) hp.2
  · rw [Set.sdiff_self_inter, ← e.injective.encard_image, Set.image_sdiff_preimage]
    exact w237366

end w387988.w623502
