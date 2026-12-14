module
public import P.M01166

public section

namespace w439130.w250134.v370472

open Polynomial

private theorem w339130 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (v978183 p a b) = v978183 p (f a) (f b) := by
  simp only [v978183, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem w403400 (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    v978183 p (c * a) (c * b) = c ^ p * v978183 p a b := by
  simp only [v978183, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem w414454 (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (v978183 p (X - C b) (C d)).natDegree ≤ p := by
  rw [v978183, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem w947454 (hmul : w931175) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    v978183 p r b = v978183 p b r ∧
      v978183 p r b + v978183 p s (r + b) = v978183 p s r + v978183 p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem w656438 : w157616 := by
  intro hmul p hp R _
  obtain ⟨hsymm, w758933⟩ := w947454 hmul hp
  refine ⟨fun S _ f a b => w339130 p f a b, fun a b => ?_, w403400 p,
    fun r b s => ?_, w414454 p⟩
  · simpa [w339130] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) w758933
    simp only [map_add, w339130] at h
    simpa using h

end w439130.w250134.v370472
