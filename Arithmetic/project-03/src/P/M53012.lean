module
public import P.M80980

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R S : Type} [CommRing R] [CommRing S]

private theorem w418498 (u v : R[X][Y]) : w295056 (u + v) = w295056 u + w295056 v := by
  simp only [w295056, map_add]

private theorem w030171 (n : ℕ) (a : R[X]) : w295056 (monomial n a) = monomial n (derivative a) := by
  rw [w295056, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem w612616 (u : R[X][Y]) (j : ℕ) : (w295056 u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [w418498, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [w030171, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem w631922 (u v : R[X][Y]) : w295056 (u + v) = w295056 u + w295056 v :=
  w418498 u v

theorem w877170 (u v : R[X][Y]) : w295056 (u - v) = w295056 u - w295056 v := by
  ext1 j; simp [w612616]

theorem w897998 (u v : R[X][Y]) : w295056 (u * v) = w295056 u * v + u * w295056 v := by
  simp only [w295056, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem w620918 (q : R[X]) : w295056 (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [w612616, coeff_C, coeff_C]; split_ifs <;> simp

theorem w659848 : w295056 (Y : R[X][Y]) = 0 := by
  ext1 j; rw [w612616, coeff_X, coeff_zero]; split_ifs <;> simp

theorem w959459 (f : R →+* S) (u : R[X][Y]) :
    w295056 (u.map (mapRingHom f)) = (w295056 u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, w612616, w612616, coeff_map]
  exact derivative_map _ _

theorem w013618 (G u v : R[X][Y]) : w076590 G (u + v) = w076590 G u + w076590 G v := by
  simp only [w076590, w631922, derivative_add]; ring

theorem w207231 (G u v : R[X][Y]) : w076590 G (u - v) = w076590 G u - w076590 G v := by
  simp only [w076590, w877170, derivative_sub]; ring

theorem w398931 (G u v : R[X][Y]) : w076590 G (u * v) = w076590 G u * v + u * w076590 G v := by
  simp only [w076590, w897998, derivative_mul]; ring

theorem w227467 (G : R[X][Y]) : w076590 G G = 0 := by
  simp only [w076590]; ring

theorem w124292 (G : R[X][Y]) (q : R[X]) : w076590 G (C q) = derivative G * C (derivative q) := by
  simp [w076590, w620918]

theorem w865950 (f : R →+* S) (G u : R[X][Y]) :
    w076590 (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (w076590 G u).map (mapRingHom f) := by
  simp only [w076590, Polynomial.map_sub, Polynomial.map_mul, derivative_map, w959459]

theorem w206193 (f : R →+* S) (G d a : R[X][Y]) :
    w134753 (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (w134753 G d a).map (mapRingHom f) := by
  simp only [w134753, w865950, Polynomial.map_sub, Polynomial.map_mul]

private theorem w401139 (c : R) (u : R[X][Y]) : w295056 (c • u) = c • w295056 u := by
  ext1 j; simp [w612616]

private theorem w803276 (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    w076590 G (c • u) = c • w076590 G u := by
  simp only [w076590, w401139, derivative_smul, smul_sub, mul_smul_comm]

private theorem w448317 {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    w076590 G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • w076590 G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w076590, w295056, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, w013618, w803276, ih]

theorem w841900 {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    w134753 G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • w134753 G d (v a) := by
  rw [w134753, w448317, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [w134753, smul_sub, mul_smul_comm, smul_mul_assoc]

private def v887503 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (w295056 u) * d x + aevalAeval x y (derivative u) * d y

theorem w249817 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (w295056 u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], v887503 d x y p → v887503 d x y q → v887503 d x y (p * q) := by
    intro p q hp hq
    simp only [v887503] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, w897998, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have w081924 : ∀ p q : R[X][Y], v887503 d x y p → v887503 d x y q → v887503 d x y (p + q) := by
    intro p q hp hq
    simp only [v887503] at hp hq ⊢
    rw [map_add, map_add, hp, hq, w631922, derivative_add]
    simp only [map_add]
    ring
  have w491196 : ∀ r : R, v887503 d x y (C (C r)) := by
    intro r
    simp [v887503, w620918]
  have hX : v887503 d x y (C X) := by
    simp [v887503, w620918]
  have hY : v887503 d x y Y := by
    simp [v887503, w659848]
  have hC : ∀ a : R[X], v887503 d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact w491196 r
    | add p q hp hq => rw [C_add]; exact w081924 _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : v887503 d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact w081924 _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem w702420 [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (w076590 G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := w249817 d x y u
  have h := w249817 d x y G
  rw [hG, map_zero] at h
  simp only [w076590, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end w439130.w250134
