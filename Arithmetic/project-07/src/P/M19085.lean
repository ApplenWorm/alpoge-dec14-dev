module
public import P.M91382
public import P.M98977

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

theorem w199356 (hF : w513139) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : w266749 W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : w831277 W p e) {ω : ℂ}
    {t n : ℤ} (w310437 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (w124650 : ∀ γ ∈ w036980 L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (w778996 W L z) = w778996 W L (ω * z)) (c : ZMod p) :
    w496457 e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set w306442 : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with w799220
  have w795795 : ∀ z, w306442 (w778996 W L z) = w778996 W L ((ω - m) * z) := by
    intro z
    have hmul : m • w778996 W L z = w778996 W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (w691310 hF hL) m z).symm
    have hsub : w778996 W L (ω * z - m * z) =
        w778996 W L (ω * z) - w778996 W L (m * z) :=
      map_sub (w691310 hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have w225853 : ∀ a, w306442 (e a) = 0 := by
    intro a
    have h1 := w374017 (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [w799220, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := w124650 _ ((w440993 hF hL hL he w795795).1 w225853)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have w214820 : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have w588651 : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im w214820
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 w588651 with h0 | h0
  ·
    have w795422 := congrArg Complex.re w310437
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at w795422
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end w387988
