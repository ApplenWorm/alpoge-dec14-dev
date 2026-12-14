module

public import P.M49856

@[expose] public section

namespace w387988

open WeierstrassCurve Polynomial

private lemma w532303 {K : Type} [Field K] (W : WeierstrassCurve K) {n : ℕ}
    (hn : Odd n) : W.ΨSq (n : ℤ) = W.preΨ (n : ℤ) ^ 2 := by
  simp [ΨSq_ofNat, preΨ_ofNat, Nat.not_even_iff_odd.mpr hn]

theorem w020425 : w926292 := by
  classical
  intro h K _ W P n _ hn _ hP
  cases P with
  | zero => exact absurd rfl hP
  | @some x y hxy =>
    have key := (h K W x y hxy (n : ℤ)).1
    rw [natCast_zsmul, w532303 W hn, eval_pow,
      pow_eq_zero_iff two_ne_zero] at key
    simpa [Affine.Point.xRep_some] using key

end w387988
