module
public import P.M71312
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter.w086327

def w668941 (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem w405661 (p q : ℝ[X]) (i j : ℕ) : ((w668941 p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [w668941, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem w676381 (p p' q q' : ℝ[X]) : w668941 (p * p') (q * q') = w668941 p q * w668941 p' q' := by
  simp only [w668941, Polynomial.map_mul, map_mul]
  ring

theorem w003730 (p q : ℝ[X]) (n : ℕ) : w668941 (p ^ n) (q ^ n) = w668941 p q ^ n := by
  simp only [w668941, Polynomial.map_pow, map_pow]
  ring

theorem w062242 (a b : ℝ) : w668941 (C a) (C b) = C (C (a * b)) := by
  simp only [w668941, map_C, map_mul]
  ring

def w206100 (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem w972497 (σ τ : ℝ) (p q : ℝ[X]) : w206100 σ τ (w668941 p q) = p.eval σ * q.eval τ := by
  simp only [w206100, w668941, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem w135062 (σ τ a : ℝ) : w206100 σ τ (C (C a)) = a := by
  simp [w206100]

theorem w074397 (σ τ : ℝ) : w206100 σ τ w153882 = w439279 σ τ := by
  simp [w206100, w153882, w439279]
  ring

theorem w307637 {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, w206100 σ τ P = w206100 σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem w224660 (v : Fin 3) : w153882 = w668941 (v514491 v) (v514491 v) + w668941 (v056575 v) (v056575 v) :=
  w307637 fun σ τ => by
    rw [map_add, w972497, w972497, w074397]
    exact w674175.w123885 v σ τ

theorem w784926 : ∑ v, C (C (v599770 v)) * w668941 (v514491 v) (v514491 v) = w153882 :=
  w307637 fun σ τ => by
    rw [map_sum, w074397]
    simp only [map_mul, w135062, w972497]
    exact w674175.w473052 σ τ

def v345744 (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * v514491 v ^ (r - l) * v056575 v ^ l

theorem w047705 (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : w056814 r v k l = (v345744 r v l).coeff k := rfl

theorem w631644 (r : ℕ) (v : Fin 3) (l : ℕ) :
    w668941 (v345744 r v l) (v345744 r v l) =
      (r.choose l : Polynomial ℝ[X]) * w668941 (v514491 v) (v514491 v) ^ (r - l) * w668941 (v056575 v) (v056575 v) ^ l := by
  rw [v345744, w676381, w676381, w062242, w003730, w003730, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem w380560 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem w472482 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← w380560 x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem w095008 (r : ℕ) (v : Fin 3) :
    w153882 ^ r = ∑ l ∈ range (r + 1), w668941 (v345744 r v l) (v345744 r v l) := by
  rw [w224660 v, ← w380560]
  exact sum_congr rfl fun l _ => (w631644 r v l).symm

theorem w598965 (r : ℕ) (v : Fin 3) : w056814 r v * (w056814 r v)ᵀ = w305943 r := by
  ext i j
  show ∑ l, w056814 r v i l * w056814 r v j l = ((w153882 ^ r).coeff j).coeff i
  rw [w095008 r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [w405661, w047705]

theorem w240917 (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * w668941 (v345744 r v l) (v345744 r v l) =
      C (C (r : ℝ)) * w668941 (v514491 v) (v514491 v) * w153882 ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [w224660 v, ← w472482]
  exact sum_congr rfl fun l _ => by rw [w631644]

theorem w306102 (r : ℕ) :
    ∑ v, C (C (v599770 v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * w668941 (v345744 r v l) (v345744 r v l) =
      C (C (r : ℝ)) * w153882 ^ r := by
  simp only [w240917]
  have e : ∀ v, C (C (v599770 v)) * (C (C (r : ℝ)) * w668941 (v514491 v) (v514491 v) * w153882 ^ (r - 1)) =
      (C (C (r : ℝ)) * w153882 ^ (r - 1)) * (C (C (v599770 v)) * w668941 (v514491 v) (v514491 v)) := fun v => by ring
  simp only [e, ← mul_sum, w784926]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem w172460 (r : ℕ) :
    ∑ v, v599770 v • (w056814 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (w056814 r v)ᵀ) = (r : ℝ) • w305943 r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (w306102 r)
  simp only [finset_sum_coeff, coeff_C_mul, w405661, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [w047705]
  ring

end w920300.Filter.w086327
