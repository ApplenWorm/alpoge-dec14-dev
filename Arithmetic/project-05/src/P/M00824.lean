module
public import P.M29544
public import P.M04380

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w967015 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨w864562, hj⟩ := w513829
  obtain ⟨-, -, -, hmono, -, -, -, -, w642635, -⟩ := w439130.V.w618655.w174552 G w864562
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ w126701 G b' := w642635 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem w116934 : w698835 := by
  intro G G' w513829 hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind w240261 w637352 hq w938824 w003287 hf w083319
  classical
  let X : w698835.v861911 r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.v724991 g := ⟨hcard, hgen, hind, w240261, w637352, hq, w938824, w003287, hf, w083319⟩
  obtain ⟨h, hb, hW, w700477⟩ := X.w723980 w513829.1 hT hX
  refine ⟨h, (w439130.V.w618655.w951798 _ ℤ _ _ h h).1 (w967015 w513829 (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (w700477 F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast w967015 w513829 (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast w967015 w513829 (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end w387988.w430892
