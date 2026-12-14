module
public import P.M54080

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem w270824 {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_dvd_iff] at hNM
      omega
    · exact h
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

private theorem w005580 (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem w443138 : w638216 := by
  intro D S hU hE hF hC hL w498103 w858625 hMod
  refine ⟨fun n W hΔ hW => ?_, fun r k n W G θ hΔ hW hG hθ P hP => ?_⟩
  · obtain ⟨-, hδ1⟩ := w005580 n
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := w834993 hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, d, hc, hP, w795580, w348618⟩ := w498103 n W L M f hD
    refine ⟨L, M, f, c, d, hD, hNM, hMN, hc, hP, w795580, ?_⟩
    have w462571 := w270824 (s := 2 + 1 / ((n : ℝ) + 1)) (S := 3) hD.2.2.2.1 hNM hMN
      (by positivity) (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at w462571
    have hD0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
    calc (d : ℝ) ≤ D n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := w348618
      _ ≤ D n * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 3 *
            (w445573 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left w462571 hD0
      _ = (w753915 D n : ℝ) *
            (w445573 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := by
        simp only [w753915]
        push_cast
        ring
  · obtain ⟨w522544, hδ1⟩ := w005580 n
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := w834993 hU hE hF hC hL hMod W hΔ hW
    have hadm : v732368 f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := w858625 r k n W L M f G θ hD hG hadm P hP
    have w965683 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have w663229 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have w462571 := w270824 (s := 1 / 2 + θ + δ) (S := 2) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at w462571
    have w931902 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
        (w263570 (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
    set X : ℝ := w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P with hX
    have hconst : (w969248 S r k n : ℝ) = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 := by
      simp only [w969248]
      push_cast
      ring
    rw [hconst]
    by_cases hCX : 0 ≤ (S r k n : ℝ) * X
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2
          ≤ S r k n * (M : ℝ) ^ (1 / 2 + θ + δ) * w822358 (W.map (Int.castRingHom ℝ)) *
              v292456 (W.baseChange ℚ) P := hB
        _ = S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by rw [hX]; ring
        _ ≤ S r k n * X * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (w445573 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left w462571 hCX
        _ = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (w445573 W : ℝ) ^ (1 / 2 + θ + δ) *
              w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P := by
          rw [hX]; ring
    · exfalso
      have hneg : (S r k n : ℝ) * X * (M : ℝ) ^ (1 / 2 + θ + δ) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hCX) w931902
      have heq : (S r k n : ℝ) * (M : ℝ) ^ (1 / 2 + θ + δ) *
          w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P =
            S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hX]; ring
      linarith

end w387988
