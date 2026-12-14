module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField

namespace w439130.w250134

def w365766 {R : Type*} [CommRing R] (G : R[X]) (j : ℕ) : R[X] := divX^[j + 1] G

section ring

variable {R S : Type*} [CommRing R] [CommRing S]

theorem w809359 (G : R[X]) (j i : ℕ) : (w365766 G j).coeff i = G.coeff (i + j + 1) := by
  have key : ∀ n i : ℕ, (divX^[n] G).coeff i = G.coeff (i + n) := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', coeff_divX, ih]
      congr 1
      omega
  rw [w365766, key, Nat.add_assoc]

theorem w192430 (f : R →+* S) (G : R[X]) (j : ℕ) :
    w365766 (G.map f) j = (w365766 G j).map f := by
  ext i
  simp [w809359, coeff_map]

theorem w211631 (G : R[X]) (j : ℕ) :
    (w365766 G j).natDegree ≤ G.natDegree - (j + 1) := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [w809359]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem w041335 {G : R[X]} (hG : G.Monic) (h : 0 < G.natDegree) :
    w365766 G (G.natDegree - 1) = 1 := by
  ext i
  rw [w809359, coeff_one]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [↓reduceIte]
    rw [show 0 + (G.natDegree - 1) + 1 = G.natDegree by omega]
    exact hG.coeff_natDegree
  · simp only [hi.ne', ↓reduceIte]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end ring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
theorem w524160 (y : L) (j : ℕ) :
    (minpolyDiv K y).coeff j = aeval y (w365766 (minpoly K y) j) := by
  set G := minpoly K y
  set a : ℕ → L := fun k => (minpolyDiv K y).coeff k - aeval y (w365766 G k) with ha
  have step : ∀ k, a k = a (k + 1) * y := by
    intro k
    have h1 := coeff_minpolyDiv K y k
    have h2 : aeval y (w365766 G k) =
        aeval y (w365766 G (k + 1)) * y + algebraMap K L (G.coeff (k + 1)) := by
      conv_lhs => rw [← divX_mul_X_add (w365766 G k)]
      have : divX (w365766 G k) = w365766 G (k + 1) := by
        simp only [w365766]
        rw [Function.iterate_succ_apply' (f := divX) (n := k + 1)]
      rw [this, w809359]
      simp [aeval_C]
    simp only [ha, h1, h2]
    ring
  have iter : ∀ m k, a k = a (k + m) * y ^ m := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [ih k, step (k + m), pow_succ]
      rw [show k + (m + 1) = k + m + 1 by omega]
      ring
  have w641148 : a (j + ((minpolyDiv K y).natDegree + G.natDegree + 1)) = 0 := by
    simp only [ha]
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have : w365766 G (j + ((minpolyDiv K y).natDegree + G.natDegree + 1)) = 0 := by
      ext i
      rw [w809359, coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, map_zero, sub_zero]
  have := iter ((minpolyDiv K y).natDegree + G.natDegree + 1) j
  rw [w641148, zero_mul, ha] at this
  exact sub_eq_zero.mp this

variable [Algebra.IsSeparable K L] {y : L} (hy : K⟮y⟯ = ⊤)
include hy

theorem w757706 (P : K[X]) (j : ℕ) :
    Algebra.trace K L (aeval y P * aeval y (w365766 (minpoly K y) j) /
      aeval y (derivative (minpoly K y))) = (P %ₘ minpoly K y).coeff j := by
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  have hR : (P %ₘ minpoly K y).natDegree < (minpoly K y).natDegree :=
    natDegree_modByMonic_lt P (minpoly.monic hint) (minpoly.ne_one K y)
  rcases lt_or_ge j (minpoly K y).natDegree with hj | hj
  · let pb := PowerBasis.ofAdjoinSimpleEqTop hint hy
    have hgen : pb.gen = y := PowerBasis.ofAdjoinSimpleEqTop_gen hint hy
    have hdim : pb.dim = (minpoly K y).natDegree := PowerBasis.ofAdjoinSimpleEqTop_dim hint hy
    have w637352 : ∀ i < (minpoly K y).natDegree, Algebra.trace K L (y ^ i *
        (aeval y (w365766 (minpoly K y) j) / aeval y (derivative (minpoly K y)))) =
        if i = j then 1 else 0 := by
      intro i hi
      have h1 := Module.Basis.trace_mul_traceDual pb.basis ⟨i, hdim ▸ hi⟩ ⟨j, hdim ▸ hj⟩
      rw [Module.Basis.traceDual_powerBasis_eq, PowerBasis.coe_basis] at h1
      simp only [hgen, w524160, Fin.mk.injEq] at h1
      exact h1
    rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval K y), aeval_eq_sum_range' hR, mul_div_assoc, Finset.sum_mul,
      map_sum]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [smul_mul_assoc, map_smul, w637352 i (Finset.mem_range.mp hi), smul_eq_mul]]
    simp [Finset.mem_range.mpr hj]
  · have hq : w365766 (minpoly K y) j = 0 := by
      ext i
      rw [w809359, coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem w591574 (P : K[X]) :
    Algebra.trace K L (aeval y P / aeval y (derivative (minpoly K y))) =
      (P %ₘ minpoly K y).coeff ((minpoly K y).natDegree - 1) := by
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  have := w757706 hy P ((minpoly K y).natDegree - 1)
  rwa [w041335 (minpoly.monic hint) (minpoly.natDegree_pos hint), map_one,
    mul_one] at this

theorem w086223 (P : K[X]) :
    Algebra.trace K L (aeval y P) =
      ((P * derivative (minpoly K y)) %ₘ minpoly K y).coeff ((minpoly K y).natDegree - 1) := by
  have hd : aeval y (derivative (minpoly K y)) ≠ 0 :=
    Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable K y) (minpoly.aeval K y)
  rw [← w591574 hy, map_mul, mul_div_assoc, div_self hd, mul_one]

theorem w237864 (w : L) :
    w * aeval y (derivative (minpoly K y)) = ∑ j ∈ Finset.range (minpoly K y).natDegree,
      algebraMap K L (Algebra.trace K L (w * aeval y (w365766 (minpoly K y) j))) * y ^ j := by
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  have hd : aeval y (derivative (minpoly K y)) ≠ 0 :=
    Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable K y) (minpoly.aeval K y)
  obtain ⟨P, hP⟩ : ∃ P : K[X], w * aeval y (derivative (minpoly K y)) = aeval y P := by
    obtain ⟨f, hf⟩ := (PowerBasis.ofAdjoinSimpleEqTop hint hy).exists_eq_aeval'
      (w * aeval y (derivative (minpoly K y)))
    exact ⟨f, by rw [hf, PowerBasis.ofAdjoinSimpleEqTop_gen]⟩
  have hw : w = aeval y P / aeval y (derivative (minpoly K y)) := by
    rw [← hP, mul_div_cancel_right₀ _ hd]
  have hR : (P %ₘ minpoly K y).natDegree < (minpoly K y).natDegree :=
    natDegree_modByMonic_lt P (minpoly.monic hint) (minpoly.ne_one K y)
  rw [hP, ← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval K y), aeval_eq_sum_range' hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw, div_mul_eq_mul_div, w757706 hy, Algebra.smul_def]

end w439130.w250134
