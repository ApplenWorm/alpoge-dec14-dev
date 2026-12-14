module
public import P.M20256

@[expose] public section

namespace w387988

open PowerSeries WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma v491608 (ι : k⟦X⟧ →ₐ[k] K) (a : k) : ι (C a) = algebraMap k K a := by
  rw [← ι.commutes a, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private lemma w562044 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : w455211 W P) :
    P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = P.1 ^ 3 := by
  linear_combination hP.2.2

private lemma w500093 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : w455211 W P) :
    constantCoeff (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = 1 := by
  simp [hP.1, hP.2.1]

private lemma w888990 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : w455211 W P) : P.1 = 0 ↔ P.2 = 0 := by
  have w573381 := w500093 W hP
  have w961853 : (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) ≠ 0 := fun h => by simp [h] at w573381
  have h := w562044 W hP
  constructor
  · intro ht
    have h0 : P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
        C W.a₆ * P.2 ^ 2) = 0 := by rw [h, ht, zero_pow (by norm_num)]
    exact (mul_eq_zero.mp h0).resolve_right w961853
  · intro hw
    rw [hw, zero_mul] at h
    exact (pow_eq_zero_iff (by norm_num)).mp h.symm

private lemma w269895 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : w455211 W P) : constantCoeff (w735418 W P) = 1 := by
  simp [w735418, hP.1, hP.2.1]

private lemma w003250 (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    {P : k⟦X⟧ × k⟦X⟧} (hP : w455211 W P) (hU : ι (w735418 W P) ≠ 0)
    (hw : ι P.2 ≠ 0) {x y : K} (hx : x * ι P.2 = ι P.1) (hy : y * ι P.2 = -1) :
    (W.baseChange K).toAffine.Nonsingular x y := by
  have hrel := congrArg ι hP.2.2
  simp only [w735418, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, v491608]
    at hrel hU
  rw [← hx] at hrel hU
  set w := ι P.2
  have hE : y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
      (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x + algebraMap k K W.a₆) =
      0 := by
    have h3 : w ^ 3 * (y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
        (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x +
          algebraMap k K W.a₆)) = 0 := by
      linear_combination (w * (y * w - 1) + algebraMap k K W.a₁ * x * w ^ 2 +
        algebraMap k K W.a₃ * w ^ 2) * hy + hrel
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hw)
  simp only [Affine.nonsingular_iff', Affine.equation_iff', WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  refine ⟨hE, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hX, hY⟩ := hc
  apply hU
  linear_combination w * hY - x * w ^ 2 * hX + 3 * w ^ 2 * hE -
    (3 * y * w - 1 + 2 * algebraMap k K W.a₁ * x * w + 3 * algebraMap k K W.a₃ * w) * hy

private lemma w248803 {s : k⟦X⟧} (hs : constantCoeff s = 0) (p : Polynomial k) :
    constantCoeff (Polynomial.aeval s p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n => simp [hs, Polynomial.coeff_monomial]

private lemma w902369 {s : k⟦X⟧} (hs : constantCoeff s = 0)
    (hs0 : s ≠ 0) : Transcendental k s := by
  intro halg
  have hint := halg.isIntegral
  apply minpoly.coeff_zero_ne_zero hint hs0
  rw [← w248803 hs, minpoly.aeval, map_zero]

private lemma w220318 (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    (hι : Function.Injective ι) {P : k⟦X⟧ × k⟦X⟧} (hP : w455211 W P)
    (ht : P.1 ≠ 0) {x : K} (hx : x * ι P.2 = ι P.1) : Transcendental k x := by
  set v := 1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
    C W.a₆ * P.2 ^ 2
  have w573381 : constantCoeff v ≠ 0 := by simp [v, w500093 W hP]
  have w920957 := PowerSeries.mul_inv_cancel v w573381
  have w731994 : v⁻¹ ≠ 0 := fun h => by simp [h] at w920957
  set s := P.1 ^ 2 * v⁻¹ with w333378
  have hws : P.2 = P.1 * s := by
    calc P.2 = P.2 * v * v⁻¹ := by rw [mul_assoc, w920957, mul_one]
      _ = P.1 * s := by rw [w562044 W hP, w333378]; ring
  have w062821 : ι P.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr ht
  have hxs : x * ι s = 1 := by
    apply mul_left_cancel₀ w062821
    rw [hws, map_mul] at hx
    linear_combination hx
  have w852013 : ι s = x⁻¹ := eq_inv_of_mul_eq_one_right hxs
  have hs : constantCoeff s = 0 := by simp [w333378, hP.1]
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) w731994
  intro halg
  apply w902369 hs hs0
  rw [← isAlgebraic_algHom_iff ι hι, w852013]
  exact IsAlgebraic.inv_iff.mpr halg

theorem w331331 : w761181 := by
  intro k K _ _ _ W ι hι P hP
  by_cases ht : P.1 = 0
  · have hw : P.2 = 0 := (w888990 W hP).mp ht
    refine ⟨⟨0, Or.inl ⟨ht, rfl⟩, ?_⟩, ?_⟩
    · rintro Q (⟨-, hQ⟩ | ⟨x, y, h, -, -, hy⟩)
      · exact hQ
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
    · rintro x y h (⟨-, hQ⟩ | ⟨x', y', h', -, -, hy⟩)
      · exact absurd hQ (Affine.Point.some_ne_zero h)
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
  · have hw : ι P.2 ≠ 0 :=
      (map_ne_zero_iff ι hι).mpr fun h => ht ((w888990 W hP).mpr h)
    have hU : ι (w735418 W P) ≠ 0 := by
      rw [map_ne_zero_iff ι hι]
      intro h
      have := w269895 W hP
      simp [h] at this
    have hx : ι P.1 / ι P.2 * ι P.2 = ι P.1 := div_mul_cancel₀ _ hw
    have hy : -1 / ι P.2 * ι P.2 = -1 := div_mul_cancel₀ _ hw
    refine ⟨⟨.some _ _ (w003250 W ι hP hU hw hx hy),
      Or.inr ⟨_, _, _, rfl, hx, hy⟩, ?_⟩, ?_⟩
    · rintro Q (⟨h0, -⟩ | ⟨x, y, h, rfl, hx', hy'⟩)
      · exact absurd h0 ht
      · have ex : x = ι P.1 / ι P.2 := eq_div_of_mul_eq hw hx'
        have w445233 : y = -1 / ι P.2 := eq_div_of_mul_eq hw hy'
        subst ex w445233
        rfl
    · rintro x y h (⟨h0, -⟩ | ⟨x', y', h', hQ, hx', -⟩)
      · exact absurd h0 ht
      · rw [Affine.Point.some.injEq] at hQ
        rw [hQ.1]
        exact w220318 W ι hι hP ht hx'

end w387988
