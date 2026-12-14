import P.M43362

namespace w439130.v518328

open MvPolynomial NumberField Height Module V.w618655

theorem w961487 : w431317 := by
  intro G G' hL w342749 small g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.w016201 i g
  have two : g + 2 ≤ G^[1] g := hG.w188650 g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.v904578 (le_trans (by omega) two) (le_trans (by omega) two)
  have w266215 : j * g ≤ G^[3] g := hG.v904578 j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) w266215
  have hd' := hd.pow j (up 3) w266215
  obtain ⟨L, q', L₀, L₁, hq', hs, w371618⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3)) hw ne
    (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.v073861 le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.v269580 _).trans_le four
  have key := w342749 (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.v904578 L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.v904578 succ L₄)) ne hq'
    (w968506 (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using w371618 i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.v073861 (hG.v707039
    (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 5 _)))) (by norm_num)
  refine key.imp (w211533 hb) fun h => ?_
  rw [w867104, w867104] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have w298992 : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← w298992]
    ring
  push_cast
  nlinarith

end w439130.v518328
