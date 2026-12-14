import P.M87475
import P.M62411
import P.M87602

namespace w439130.w494928

open MvPolynomial NumberField Height Module V.w618655 v518328

def w524132 (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → w379801 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M), g ≤ s → v999155 s B e ![] →
    X.v074912 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.w374723 B a 0 X.x

theorem w154650 {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → w379801 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (w913018 : v093109) (w312980 : w382627 G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : w379801 M), g ≤ s →
      v999155 s B e ![] → X.v074912 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, w329431 X B v) :
    w524132 G' Q := by
  intro g s M r B e X w648733 hd hX ne pos hQ
  obtain ⟨v, w573381, hm⟩ := many g s M r B e X w648733 hd hX ne pos hQ
  refine ⟨_, ?_, w913018 M r _ v B X hm (w312980 s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.v815322
  have two : s + 2 ≤ G^[1] s := hG.w188650 s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.v707039 two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.v904578 (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.v049081 (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.v904578 (hG.v904578 (hG.up a (by norm_num)) w573381) (hG.up b (by norm_num))
  have d := hG.v707039 c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.v904578 (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.v049081 (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem w093684 {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → w379801 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : w767388 G) (hL : Lift G₁ G') (w727006 : v074912.v602443 G) (w691511 : v518328.v633830 G G₁) (w342749 : w072976 G)
    (w641148 : w524132 G Q) : w402728 G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := w691511 (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.w188650 _
    exact b.trans (hL.le (h₁.v073861 (le_trans (by omega) (h₁.v707039 two two))) (by norm_num))
  have hc := w332190 (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have w648733 : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.w188650 s
  obtain ⟨m, hm, w243037⟩ : ∃ m ≤ G s, X.w374723 B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.v584922 n₀ O hO.1) hO.2.1⟩
    refine w641148 g s M r B e X w648733 ⟨by omega, fun j => ⟨(hd.2.1 j).1, w586498 w648733 (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := w727006.2.2.2.2.2.2.2.2.1 X.w328027 s _ X.x X.T ρ rfl hX (w586498 w648733 hρ) h
    exact free ⟨H, H₀, w586498 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.v073861 (hG.v707039 (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (w342749 (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, w586498 (by omega) (hd.2.1 j).2⟩, fun i => w586498 (by omega) (w721313 i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using w243037.w166485) F y sp).resolve_left
    fun h => free (w211533 (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.v707039 hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.w188650 _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have w755921 : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right w755921 hc, mul_le_mul_of_nonneg_right w755921 hh]

end w439130.w494928
