import Mathlib
import P.M65277
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

open Polynomial

section w610532

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

private lemma w153739 (p : K[X]) :
    ∃ b : A, b ≠ 0 ∧ ∃ q : A[X], q.map (algebraMap A K) = C (algebraMap A K b) * p := by
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors A) p, ?_⟩
  rw [hq, ← smul_eq_C_mul, algebraMap_smul]

omit [IsDomain A] in
private lemma w189406 :
    Function.Injective (Polynomial.map (algebraMap A K)) :=
  Polynomial.map_injective _ (IsFractionRing.injective A K)

private lemma w049484 {P Q : A[X]}
    (h : P.map (algebraMap A K) ∣ Q.map (algebraMap A K)) : ∃ e : A, e ≠ 0 ∧ P ∣ C e * Q := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨e, he, s₀, hs₀⟩ := w153739 (A := A) s
  refine ⟨e, he, s₀, w189406 (K := K) ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, hs, hs₀, map_C]
  ring

variable [CharZero K]

private lemma w036351 {p : K[X]} (hp : p ≠ 0) :
    ∃ r : K[X], r.Separable ∧ ∃ n, 0 < n ∧ p ∣ r ^ n := by
  classical
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hp
  exact ⟨UniqueFactorizationMonoid.radical p,
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical, n + 1,
    n.succ_pos, hn.trans (pow_dvd_pow _ n.le_succ)⟩

variable (K) in
include K in
private lemma w414692 {P : A[X]} (hP : P ≠ 0) :
    ∃ (Q : A[X]) (c : A) (n : ℕ) (u v : A[X]),
      c ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C c := by
  set f := algebraMap A K
  have hPK : P.map f ≠ 0 := fun h0 =>
    hP (w189406 (K := K) (by rw [h0, Polynomial.map_zero]))
  obtain ⟨r, hr, n, hn, hdvd⟩ := w036351 hPK
  obtain ⟨b, hb, r₀, hr₀⟩ := w153739 (A := A) r
  have hinj := IsFractionRing.injective A K
  have hfb : f b ≠ 0 := (map_ne_zero_iff f hinj).mpr hb
  have w252441 : P.map f ∣ (r₀ ^ n).map f := by
    rw [Polynomial.map_pow, hr₀, mul_pow]
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨e, he, hPe⟩ := w049484 w252441
  have hfe : f e ≠ 0 := (map_ne_zero_iff f hinj).mpr he
  have hQ : (C e * r₀).map f = C (f e * f b) * r := by
    rw [Polynomial.map_mul, hr₀, map_C, C_mul]
    ring
  have hsep : ((C e * r₀).map f).Separable := by
    rw [hQ]
    exact Separable.unit_mul (isUnit_C.mpr (mul_ne_zero hfe hfb).isUnit) hr
  have w398051 : P ∣ (C e * r₀) ^ n := by
    refine hPe.trans ?_
    rw [mul_pow]
    exact mul_dvd_mul_right (dvd_pow_self _ hn.ne') _
  generalize C e * r₀ = Q at hsep w398051
  obtain ⟨a, a', hK⟩ := hsep
  obtain ⟨c₁, hc₁, a₀, ha₀⟩ := w153739 (A := A) a
  obtain ⟨c₂, hc₂, w519931, ha₀'⟩ := w153739 (A := A) a'
  refine ⟨Q, c₁ * c₂, n, C c₂ * a₀, C c₁ * w519931, mul_ne_zero hc₁ hc₂, hn, w398051,
    w189406 (K := K) ?_⟩
  have h1 : (C c₂ * a₀ * Q + C c₁ * w519931 * derivative Q).map f =
      C (f c₁ * f c₂) * (a * Q.map f + a' * derivative (Q.map f)) := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, ← Polynomial.derivative_map, ha₀, ha₀', map_C, map_C, C_mul]
    ring
  rw [h1, hK, mul_one, map_C, map_mul f c₁ c₂]

end w610532

theorem w419449 : w006284 := by
  classical
  intro d ι _ P hP
  choose Q c n u v hc hn hdvd huv using fun j =>
    w414692 (FractionRing (MvPolynomial d ℂ)) (hP j)
  have hQ : ∀ j, Q j ≠ 0 := fun j h0 => by
    have h := huv j
    rw [h0, derivative_zero, mul_zero, mul_zero, add_zero] at h
    exact hc j (C_eq_zero.mp h.symm)
  have w713276 : ∏ j, c j * (Q j).leadingCoeff ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hc j) (leadingCoeff_ne_zero.mpr (hQ j))
  have w672845 : ∀ j, c j * (Q j).leadingCoeff ∣ ∏ j, c j * (Q j).leadingCoeff :=
    fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  refine ⟨⟨Q, _, w713276, fun j => (dvd_mul_left _ _).trans (w672845 j), fun j => ?_⟩,
    fun j => ⟨n j, hn j, hdvd j⟩⟩
  obtain ⟨t, ht⟩ := (dvd_mul_right (c j) _).trans (w672845 j)
  exact ⟨C t * u j, C t * v j, by rw [ht, C_mul, ← huv j]; ring⟩

end w810138.w468798
