import P.M43362

namespace w439130.v518328

open MvPolynomial NumberField Height Module V.w618655

theorem w379801.v584922 {M : ℕ} (X : w379801 M) (h : X.n = 0) (O : ValuationSubring X.K)
    (hO : ∀ a : ℚ, algebraMap ℚ X.K a ∈ O) : O = ⊤ := by
  have : IsEmpty (Fin X.n) := h ▸ inferInstance
  have alg : Algebra.IsAlgebraic ℚ X.K := X.basis.isEmpty_iff_isAlgebraic.1 inferInstance
  refine top_unique fun a _ => ?_
  obtain ⟨P, monic, root⟩ := (alg.isAlgebraic a).isIntegral
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O a from
    ⟨P.map ((algebraMap ℚ X.K).codRestrict O hO), monic.map _, by rw [Polynomial.eval₂_map]; exact root⟩)
  exact hc ▸ c.2

theorem w755020 : w276543 := by
  intro G G₁ G' hG hL w727006 w691511 w342749 g M r N B e p α β hd hα hβ F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := w691511 (g * g + g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.w188650 _
    have sq : g * g ≤ G₁^[1] (g + d) := h₁.v904578 (i := 0) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact b.trans (hL.le (h₁.v073861 (le_trans (by omega) (h₁.v707039 sq two))) (by norm_num))
  have hc := w332190 (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have w648733 : g ≤ s := by omega
  have w398810 : d ≤ s := by omega
  obtain ⟨j, m, k, q, j₀, hw, hm, hk, hq, sec⟩ : ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g + 1 ∧ m ≤ α * j ∧
      k ≤ β * j ∧ q ≠ 0 ∧ ∀ i, X.w884518 B m k (aeval X.x (p i) ^ j * q) := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨1, 0, 0, 1, one_pos, by omega, by simpa using hα, by simpa using hβ, one_ne_zero,
        fun i O _ hO => absurd (X.v584922 n₀ O hO.1) hO.2.1⟩
    obtain ⟨j, m, k, q, j₀, hw, h⟩ := hyp X n₀ sp fun ρ hρ zero => by
      by_contra h
      obtain ⟨H, H₀, H₁, H₂⟩ := w727006.2.2.2.2.2.2.2.2.1 X.w328027 s _ X.x X.T ρ rfl hX (w586498 w648733 hρ) h
      exact free ⟨H, H₀, w586498 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
    exact ⟨j, m, k, q, j₀, by omega, h⟩
  have hb : G (s + d) ≤ G^[9] s := hG.up (hG.v073861 (hG.v707039 (i := 0) le_rfl w398810)) (by norm_num)
  have key := (w342749 s M r N m k B e _ X q (hd.pow j w648733 (by nlinarith)) hX (by omega)
    (ne.imp fun l hl h => hl (sp _ h)) hq (fun i => by simpa only [map_pow] using sec i) F y sp).resolve_left
    fun h => free (w211533 hb h)
  rw [w867104] at key
  have hj : (1 : ℝ) ≤ j := Nat.one_le_cast.2 j₀
  have hb' : (G (s + d) : ℝ) ≤ j * G' (g + d) :=
    (Nat.cast_le.2 (hb.trans top)).trans (le_mul_of_one_le_left (by positivity) hj)
  have hε : (1 / (s + 1) : ℝ) ≤ j * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ w648733)).trans
      (le_mul_of_one_le_left (by positivity) hj)
  refine le_of_mul_le_mul_left (key.trans ?_) (one_pos.trans_le hj)
  nlinarith [mul_le_mul_of_nonneg_right hm hc, mul_le_mul_of_nonneg_right hk hh, mul_le_mul_of_nonneg_right hε hh]

end w439130.v518328
