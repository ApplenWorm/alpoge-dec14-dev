module
public import P.M23286

@[expose] public section

noncomputable section

namespace w387988.w623502

private def w675961 (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma w589327 (O : ℂ) : w675961 O O = 0 := by
  simp [w675961]

private lemma w179839 (O : ℂ) : Function.Injective (w675961 O) := by
  intro z w h
  simpa [w675961] using h

private lemma w160839 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖w675961 O z - w675961 O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [w675961, w675961, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma w072449 {O : ℂ} {S : Set ℂ}
    (hS : w209991 S) (hO : O ∈ S) :
    w209991 (w675961 O '' S) := by
  rintro _ ⟨z, w055033, rfl⟩ _ ⟨w, w945463, rfl⟩
  obtain ⟨q, hq⟩ := hS z w055033 w w945463
  obtain ⟨q₁, hq₁⟩ := hS z w055033 O hO
  obtain ⟨q₂, hq₂⟩ := hS w w945463 O hO
  rcases eq_or_ne z O with rfl | w490566
  · refine ⟨q₂⁻¹, ?_⟩
    rw [w589327, zero_sub, norm_neg, w675961, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | w322930
  · refine ⟨q₁⁻¹, ?_⟩
    rw [w589327, sub_zero, w675961, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [w160839 w490566 w322930, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma w119415 {w d : ℂ} (hw : w ≠ 0) :
    ‖w - d‖ = ‖d‖ ↔ (d * w⁻¹).re = 1 / 2 := by
  have hn : w.re * w.re + w.im * w.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hw
    rwa [Complex.normSq_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show d.re * (w.re / (w.re * w.re + w.im * w.im)) - d.im * (-w.im / (w.re * w.re + w.im * w.im))
      = (d.re * w.re + d.im * w.im) / (w.re * w.re + w.im * w.im) by ring, div_eq_iff hn]
  constructor <;> intro h <;> linarith

private lemma w629726 {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
    (hA : ∀ u ∈ A, (d * u).re = 1 / 2) : Collinear ℝ A := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hd
    rwa [Complex.normSq_apply] at h
  have hn' : d.re ^ 2 + d.im ^ 2 ≠ 0 := by rwa [sq, sq]
  refine (collinear_iff_exists_forall_eq_smul_vadd A).2
    ⟨⟨d.re / (2 * (d.re * d.re + d.im * d.im)), -d.im / (2 * (d.re * d.re + d.im * d.im))⟩,
      ⟨d.im, d.re⟩, fun u hu => ⟨(d.re * u.im + d.im * u.re) / (d.re * d.re + d.im * d.im), ?_⟩⟩
  have h := hA u hu
  rw [Complex.mul_re] at h
  rw [vadd_eq_add, Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (2 * d.re) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (-(2 * d.im)) * h

private lemma w540629 {d u₁ w188269 : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : w188269 ∈ A) (w713276 : u₁ ≠ w188269) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * w188269).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu w713276)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem w323864 : w094364 := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, w903384⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have w538962 := hTS w903384
  have hρ : ρ = ‖O - c‖ := by rw [← hc O w903384, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have w645889 : ∀ z ∈ T, z ≠ O → ((c - O) * w675961 O z).re = 1 / 2 := fun z hz w490566 => by
    refine (w119415 (sub_ne_zero.mpr w490566)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (w675961 O '' (T \ {O})).encard := by
    rw [(w179839 O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one w903384]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', w836443, w789728, hT''⟩ := hL _ _ (w072449 hS w538962)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (w629726 hd (by rintro _ ⟨z, ⟨w650175, w490566⟩, rfl⟩; exact w645889 z w650175 w490566))
  have w562577 : 1 < (w675961 O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (w675961 O '' (T \ {O})).encard
        ≤ (w675961 O '' (T \ {O}) ∩ T'' ∪ (w675961 O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases w070823 : u ∈ T''
          · exact Or.inl ⟨hu, w070823⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, w070823⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h w789728)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, w188269, ⟨⟨z₁, ⟨w950147, w333881⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨w654914, w293885⟩, rfl⟩, hu₂⟩, w713276⟩ :=
    Set.one_lt_encard_iff.1 w562577
  have w706694 := w540629 hT'' hu₁ hu₂ w713276 (w645889 z₁ w950147 w333881) (w645889 z₂ w654914 w293885)
  have w579418 : (0 : ℂ) ∉ T'' := fun h => by simpa using w706694 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (w675961 O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      w675961 O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨w055033, hz⟩, rfl⟩)
    · exact ⟨⟨O, w538962, w589327 O⟩, w579418⟩
    refine ⟨⟨z, w055033, rfl⟩, fun h => hz ⟨w055033, ?_⟩⟩
    have w490566 : z ≠ O := by
      rintro rfl
      exact w579418 (w589327 z ▸ h)
    have h' := (w119415 (sub_ne_zero.mpr w490566)).2 (w706694 _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ w675961 O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨w055033, hz⟩, h⟩
    rw [← w589327 O] at h
    exact hz ⟨w055033, w179839 O h ▸ hc O w903384⟩
  have h := (Set.encard_le_encard hsub).trans w789728
  rw [Set.encard_insert_of_notMem hnot, (w179839 O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end w387988.w623502
