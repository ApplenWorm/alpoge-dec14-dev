module
public import P.M32131
public import P.M54223
public import P.M36390

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

private theorem w779398.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : w779398 F K n B) (hB : B ≤ B') : w779398 F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem w194980.v047965.w177899 {G : ℕ → ℕ} (hG : w767388 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : w194980 g d} {J : ℝ} {e : Fin (w738265 g d) → X.K} (he : X.v047965 J e) :
    w779398 X.F X.K (8 * g - 8) ((w126701^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := w194980.w549987 (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have w376869 : 8 ≤ G^[2] b := hG.v764192 (i := 0) (by norm_num)
  have w264754 : 8 * g ≤ G^[3] b := hG.v904578 w376869 (hG.v558824 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.v796781 w264754
  have h4 : 4 ≤ G^[3] b := hG.v764192 (i := 1) (by norm_num)
  have w520164 : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.v049081 hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.v904578 (hG.up w376869 (by omega)) w520164
  have w400209 := w194980.w889952.w344551 hG hg (hG.v558824 5 hgb) (hG.v558824 5 hd) hc he hE
  have w734129 : ∀ i j, w351061.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    w165395.1 ((w438057 X.F J).w940624 hG ((w438057 X.F J).v185148.w940624 hG w400209 j) i)
  have w527694 := w053167 hE.w342427 (hE.w641877 hg) w734129
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.v749740 hn
  have w344415 : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.v049081 hs (hG.v764192 (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.v904578 (hG.up w344415 (by omega)) le_rfl
  have w513829 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ w126701^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ w126701^[1] G b := hG.w033403 (by norm_num) hN
    exact hG.w775925 h1 (by norm_num)
  refine w527694.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast w513829

end w439130.w250134
