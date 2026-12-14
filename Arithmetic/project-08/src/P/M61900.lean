module
public import P.M52356

@[expose] public section

namespace w387988.w623502

private theorem w340059 {S : Set ℂ} (hS : w209991 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    w209991 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem w271356 {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (w535117 : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, w573381⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := w573381 z hz
  obtain ⟨s, hs⟩ := w573381 U hU
  have w401429 : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 w535117.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have w961853 : v ≠ 0 := right_ne_zero_of_mul w401429
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ w961853, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem w570856 {O U z : ℂ} (w535117 : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 w535117.symm
  have w795422 : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, w795422, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem w123360 : w685460 := by
  intro B w329265 S T hS hTS hB hT
  have w618193 : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have w952356 : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, w903384, U, hUT, w535117⟩ := Set.one_lt_encard_iff_nontrivial.1 w952356
  have hd : U - O ≠ 0 := sub_ne_zero.2 w535117.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have w688553 : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine w618193.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, w271356 hT w903384 hUT w535117 hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS w903384, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨w055033, hz⟩, rfl⟩
          exact ⟨⟨z, w055033, rfl⟩, fun h ↦ hz ⟨w055033, h⟩⟩
      _ ≤ 4 := w329265 _ (w340059 hS (hTS w903384) (hTS hUT)) h0 h1 w688553
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, w570856 w535117 hz.2⟩

end w387988.w623502
