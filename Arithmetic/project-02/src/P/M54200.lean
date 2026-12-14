module
public import P.M41613
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section
namespace w439130.w534333
open w439130.v875870 MvPolynomial

namespace w739132

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem w385243 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : w513250 d u) (i : Fin n) (x : K) :
    v511422 d (Function.update u i x) = d i x := by
  classical
  have hM : (Matrix.of fun a b => d b (Function.update u i x a)) =
      ((1 : Matrix (Fin n) (Fin n) K).updateCol i fun b => d b x).transpose := by
    ext a b
    by_cases ha : a = i
    · subst ha
      simp
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.updateCol_apply, Function.update_of_ne ha,
        if_neg ha, Matrix.one_apply, h b a]
  rw [v511422, hM, Matrix.det_transpose, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem w936188 (δ : Derivation ℚ K K) (u : Fin n → K) (P : MvPolynomial (Fin n) ℚ) :
    δ (aeval u P) = ∑ i, aeval u (pderiv i P) * δ (u i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using δ.map_algebraMap a
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    have hX : ∑ i, aeval u p * aeval u (pderiv i (X j : MvPolynomial (Fin n) ℚ)) * δ (u i) =
        aeval u p * δ (u j) := by
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [pderiv_X_of_ne (Ne.symm hij)]; simp)
        (by simp)]
      simp
    have w220495 : ∀ i, aeval u (pderiv i (p * X j)) * δ (u i) =
        u j * (aeval u (pderiv i p) * δ (u i)) +
          aeval u p * aeval u (pderiv i (X j : MvPolynomial (Fin n) ℚ)) * δ (u i) := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul,
      Finset.sum_congr rfl fun i _ => w220495 i, Finset.sum_add_distrib, hX, Finset.mul_sum]
    ring

theorem w023564 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : v511422 d u ≠ 0) :
    AlgebraicIndependent ℚ u := by
  classical
  have w836756 : ∀ P : MvPolynomial (Fin n) ℚ, aeval u P = 0 → ∀ i, aeval u (pderiv i P) = 0 := by
    intro P hP
    by_contra w713276
    push_neg at w713276
    obtain ⟨i, hi⟩ := w713276
    apply h
    rw [v511422, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => aeval u (pderiv i P), fun h0 => hi (congrFun h0 i), funext fun k => ?_⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← w936188, hP, map_zero]
  rw [algebraicIndependent_iff]
  intro P hP
  induction hm : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ m ih =>
  by_contra hP0
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, totalDegree_eq_zero_iff_eq_C] at hm
    rw [hm, aeval_C, map_eq_zero_iff _ (algebraMap ℚ K).injective] at hP
    exact hP0 (by rw [hm, hP, map_zero])
  · obtain ⟨s, hs, w126071⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hP0)) fun s => s.sum fun _ e => e
    have w387345 : (s.sum fun _ e => e) = m := by rw [← w126071]; exact hm
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra w264725
      push_neg at w264725
      have : s = 0 := Finsupp.ext w264725
      rw [this, Finsupp.sum_zero_index] at w387345
      omega
    have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hcoeff : (pderiv i P).coeff (s - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv, tsub_add_cancel_of_le hle]
      exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _)
    have hlt : (pderiv i P).totalDegree < m := by
      rw [totalDegree, Finset.sup_lt_iff (by simpa using hpos)]
      intro t ht
      have ht' : P.coeff (t + Finsupp.single i 1) ≠ 0 := by
        intro h0
        rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at ht
        exact ht rfl
      have := le_totalDegree (mem_support_iff.mpr ht')
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        hm] at this
      omega
    exact hcoeff (by rw [ih _ hlt (pderiv i P) (w836756 P hP i) rfl]; simp)

theorem w326537 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : v511422 d u ≠ 0) :
    ∃ D : Fin n → Derivation ℚ K K, w513250 D u ∧ ∀ u', v511422 d u' = v511422 D u' * v511422 d u := by
  classical
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => d b (u a) with w357003
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  let D : Fin n → Derivation ℚ K K := fun j => ∑ k, M⁻¹ k j • d k
  have hD : ∀ j x, D j x = ∑ k, d k x * M⁻¹ k j := by
    intro j x
    simp [D, Derivation.coe_sum_linearMap, mul_comm]
  refine ⟨D, fun i j => ?_, fun u' => ?_⟩
  · have := congrFun (congrFun (Matrix.mul_nonsing_inv M hU) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [hD, eq_comm]
    simpa [M, eq_comm] using this.symm
  · have w728137 : (Matrix.of fun a b => D b (u' a)) = (Matrix.of fun a b => d b (u' a)) * M⁻¹ := by
      ext a b
      simp [hD, Matrix.mul_apply]
    show (Matrix.of fun a b => d b (u' a)).det = (Matrix.of fun a b => D b (u' a)).det * M.det
    have hinv := Matrix.det_nonsing_inv_mul_det M hU
    rw [w728137, Matrix.det_mul]
    linear_combination (-(Matrix.of fun a b => d b (u' a)).det) * hinv

end w739132

public theorem w518908 : w739132 := fun _ _ _ _ _ _ =>
  ⟨fun h i x => w739132.w385243 h i x,
    fun h => ⟨w739132.w023564 h, w739132.w326537 h⟩⟩

end w439130.w534333
