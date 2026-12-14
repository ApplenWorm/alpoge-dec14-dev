module
public import P.M15497

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem w270824 {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hNM
    omega
  have hle : M ≤ 2 ^ 12 * 3 ^ 3 * N := Nat.le_of_dvd (by positivity) hMN
  have w001909 : (M : ℝ) ≤ (2 : ℝ) ^ 12 * 3 ^ 3 * N := by exact_mod_cast hle
  calc (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3 * N) ^ s := rpow_le_rpow (Nat.cast_nonneg _) w001909 hs
    _ = ((2 : ℝ) ^ 12 * 3 ^ 3) ^ s * (N : ℝ) ^ s := mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hsS)
        (rpow_nonneg (Nat.cast_nonneg _) _)

private theorem w834993 (hU : w778656) (hE : w224247)
    (hF : w900583) (hC : w665571) (hL : w721539) (hMod : w656397)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : w588313 W) :
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2), w868674 W L f ∧
      w917580 f ∧ w445573 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * w445573 W := by
  have w588896 : (W.baseChange ℚ).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have w516347 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  obtain ⟨M, f, hM, hf, hfr⟩ := hMod _ w588896
  obtain ⟨L, w493687⟩ := hU _ w516347
  have ha := hE W hΔ hW
  have w464930 := hF M f _ hM hf (by rw [ha.2.1]; exact one_ne_zero) hfr
  exact ⟨L, M, f, ⟨hΔ, hW, w493687, hM, hf⟩, hfr, hC W M f _ hΔ ha hf, hL W _ M hΔ ha w464930⟩

theorem w965569 : w790860 := by
  intro hU hE hF hC hL _ _ w498103 w858625 hMod
  refine ⟨fun δ hδ => ?_, fun r k δ hδ => ?_⟩
  · obtain ⟨C, hC'⟩ := w498103 δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ), fun W hΔ hW => ?_⟩
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := w834993 hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, D, hc, hP, w795580, w348618⟩ := hC' W L M f hD
    refine ⟨L, M, f, c, D, hD, hNM, hMN, hc, hP, w795580, ?_⟩
    have w462571 := w270824 (s := 2 + δ) hD.2.2.2.1 hNM hMN (by positivity) le_rfl
    have w931902 : 0 < (M : ℝ) ^ (2 + δ) := rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have w819175 : 0 ≤ C := by
      by_contra h
      have hneg : C * (M : ℝ) ^ (2 + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) w931902
      linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := w348618
      _ ≤ C * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (w445573 W : ℝ) ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left w462571 w819175
      _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (w445573 W : ℝ) ^ (2 + δ) := by ring
  · obtain ⟨C, hC'⟩ := w858625 r k δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ), fun W G θ hΔ hW hG hθ P hP => ?_⟩
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := w834993 hU hE hF hC hL hMod W hΔ hW
    have hadm : v732368 f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := hC' W L M f G θ hD hG hadm P hP
    have w965683 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have w663229 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    have w462571 := w270824 (s := 1 / 2 + θ + δ) (S := 3 / 4 + δ) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    have w931902 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    by_cases hCX : 0 ≤ C * (w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P)
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2
          ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ) * w822358 (W.map (Int.castRingHom ℝ)) *
              v292456 (W.baseChange ℚ) P := hB
        _ = C * (w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P) *
              (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
        _ ≤ C * (w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P) *
              (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (w445573 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left w462571 hCX
        _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (w445573 W : ℝ) ^ (1 / 2 + θ + δ) *
              w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P := by ring
    · exfalso
      have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
          (w263570 (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
      have hneg : C * (w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P) *
          (M : ℝ) ^ (1 / 2 + θ + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hCX) w931902
      have heq : C * (M : ℝ) ^ (1 / 2 + θ + δ) * w822358 (W.map (Int.castRingHom ℝ)) *
          v292456 (W.baseChange ℚ) P = C * (w822358 (W.map (Int.castRingHom ℝ)) *
            v292456 (W.baseChange ℚ) P) * (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
      linarith

end w387988
