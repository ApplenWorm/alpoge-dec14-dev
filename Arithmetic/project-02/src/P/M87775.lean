import P.M22077
import P.M59871

namespace w439130.w902588.w647378.w001147

open w439130.w902588

theorem w400010 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) (P : w877358 k F) {t : F} (ht : P.v121985 t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.v511322] at ht
    exact lt_irrefl _ ht
  · rw [hL.w041664 k F P c hc] at ht
    exact lt_irrefl _ ht

theorem w369496 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (P : w877358 k F) {t : F} (ht : P.v121985 t < 0) : ¬ P.v494659 0 t := by
  rintro (h | h)
  · rw [h, P.v511322] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem w202620 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : w877358 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : w647378.w486150 F a b c x y P)
    (p : Fin 2 → k) (hp : w647378.w457638 (w647378.w284285 a b c) p) :
    (∃ Q : w877358 k F, ∀ i, Q.v494659 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : w877358 k F, (∀ i, Q.v494659 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : w877358 k F, (∀ i, Q'.v494659 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.v494659 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.v121985 x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.v121985 y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : w877358 k F, Q.v494659 0 x → Q.v494659 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (w369496 Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : w877358 k F, Q.v494659 0 y → Q.v494659 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (w369496 Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := w709043 hL ha hb hab hIs
  obtain ⟨hm1, w110546⟩ := w672467 (a := a) (b := b) c
  obtain ⟨hm0, w579870⟩ := w850187 (a := a) c (by omega) (by omega) hc
  have hpx := w799700 hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := w799700 hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (w647378.w284285 a b c) = 0 := hIs.eq
  have hX := w320651 hL 0 1 (by decide) ![x, y] (w647378.w284285 a b c) heq hm1
    (by rw [w110546]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using w400010 hL P hxa) p hp.1
  have hY := w320651 hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * w647378.w284285 a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [w579870]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using w400010 hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end w439130.w902588.w647378.w001147
