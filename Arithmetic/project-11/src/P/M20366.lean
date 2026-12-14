import Mathlib

noncomputable section

namespace w403962

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def w059040 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def w009119 (G u : R[X][X]) : R[X][X] :=
  derivative G * w059040 u - w059040 G * derivative u

def w885033 (G u : R[X][X]) : R[X][X] :=
  derivative G * w009119 G u - u * w009119 G (derivative G)

end CommRing

def w957855 {K : Type} [Field K] (G u w : K[X][X]) : Prop := w885033 G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem w290188 (u : R[X][X]) (i : ℕ) :
    (w059040 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [w059040, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem w313829 {K : Type} [Field K] : w059040 (0 : K[X][X]) = 0 := by
  simp [w059040]

theorem w908583 {R : Type} [CommRing R] (P Q : R[X][X]) :
    w059040 (P + Q) = w059040 P + w059040 Q := by
  ext1 i
  simp [w290188]

section Field

variable {K : Type} [Field K]

theorem w847710 (a b : K[X][X]) :
    w059040 (a * b) = w059040 a * b + a * w059040 b := by
  ext1 n
  simp [w290188, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem w706795 (q : K[X]) : w059040 (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [w290188, coeff_C, *]

theorem w114628 (c : K) : w059040 (C (C c) : K[X][X]) = 0 := by
  rw [w706795, derivative_C, map_zero]

end Field

theorem w985794 {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    w059040 (C (C c) * P) = C (C c) * w059040 P := by
  ext1 i
  simp [w290188, coeff_C_mul]

theorem w630013 {K : Type} [Field K] (Q : K[X][X]) :
    (w059040 Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [w290188, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem w725748 {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (w059040 u).map (mapRingHom φ) = w059040 (u.map (mapRingHom φ)) := by
  ext1 i
  simp [w290188, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem w413170 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    w059040 (∑ i ∈ s, f i) = ∑ i ∈ s, w059040 (f i) := by
  ext1 n
  simp [w290188, finsetSum_coeff]

theorem w736136 (a b : K[X][X]) :
    w009119 G (a + b) = w009119 G a + w009119 G b := by
  simp only [w009119, w908583, derivative_add]
  ring

theorem w387151 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    w009119 G (∑ i ∈ s, f i) = ∑ i ∈ s, w009119 G (f i) := by
  simp only [w009119, w413170, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem w541227 (a b : K[X][X]) :
    w009119 G (a * b) = w009119 G a * b + a * w009119 G b := by
  simp only [w009119, w847710, derivative_mul]
  ring

theorem w947990 (q : K[X]) :
    w009119 G (C q) = derivative G * C (derivative q) := by
  simp [w009119, w706795]

theorem w818627 : w009119 G 1 = 0 := by
  simpa using w947990 G 1

theorem w941127 : w009119 G G = 0 := by
  rw [w009119, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem w751930 (G u : K[X][X]) (c : K) :
    w009119 G (C (C c) * u) = C (C c) * w009119 G u := by
  simp only [w009119, w985794, derivative_C_mul]
  ring

theorem w019337 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (w009119 G u).map (mapRingHom f) =
      w009119 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [w009119, derivative_map, w725748]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem w464935 (G P Q : R[X][X]) :
    w885033 G (P + Q) = w885033 G P + w885033 G Q := by
  simp only [w885033, w009119, w908583, derivative_add]
  ring

theorem w670570 (G : R[X][X]) (c : R) (P : R[X][X]) :
    w885033 G (C (C c) * P) = C (C c) * w885033 G P := by
  simp only [w885033, w009119, w985794, derivative_C_mul]
  ring

theorem w653942 (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    w885033 G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * w885033 G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w885033, w009119, w059040]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, w464935, w670570, ih]

theorem w801523 (G : R[X][X]) : w885033 G (derivative G) = 0 := by
  rw [w885033, mul_comm, sub_self]

theorem w918333 {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (w885033 G u).map (mapRingHom φ) =
      w885033 (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [w885033, w009119, derivative_map, w725748]

end CommRing

section Field

variable {K : Type} [Field K]

theorem w582829 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : w957855 G u w) :
    w957855 (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold w957855 at *
  rw [← w918333, h, Polynomial.map_mul]

theorem w734206 (G₁ G₂ : K[X][X]) :
    w957855 (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * w059040 G₁ - w059040 G₂ * derivative G₁))) +
        derivative G₂ * w009119 (G₁ * G₂) (derivative G₁) -
          derivative G₁ * w009119 (G₁ * G₂) (derivative G₂)) := by
  simp only [w957855, w885033, w009119, derivative_mul, derivative_add,
    w847710, w908583]
  ring

theorem w945389 {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end w403962
