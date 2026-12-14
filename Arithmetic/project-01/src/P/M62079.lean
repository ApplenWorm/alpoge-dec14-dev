import P.M36082
import P.M35698
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace w439130.w733592.w973880

private noncomputable def w254531 (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def w326203 (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (w254531 n).det

private noncomputable def w634125 (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((w254531 n).updateCol j fun k => X (Sum.inr k)).det

private theorem w786231 {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem w079479 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (w326203 n) = (Matrix.vandermonde r).det := by
  rw [w326203, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [w254531, Matrix.vandermonde_apply]

private theorem w478033 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (w634125 n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [w634125, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [w254531, hk, Matrix.vandermonde_apply]

theorem w815920 (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨w272355, w873567, w193190, hD⟩ := w753478.w902832 (w326203 n)
  choose w304689 EN w530810 hN using fun j : Fin n => w753478.w902832 (w634125 n j)
  refine ⟨w272355 + ∑ j, |w304689 j|, w873567 + ∑ j, EN j, add_nonneg w193190 (Finset.sum_nonneg fun j _ => w530810 j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have w557112 : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (w634125 n j) * (aeval (Sum.elim r s) (w326203 n))⁻¹ := by
    rw [w478033, w079479, w786231 _ γ s hmul j]
    field_simp
  have h1 : w304689 j ≤ ∑ i, |w304689 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (w304689 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => w530810 i) (Finset.mem_univ j)
  have w895881 : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have w347197 := hN j E (Sum.elim r s)
  have w319989 := hD E (Sum.elim r s)
  rw [hsum] at w347197 w319989
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 w895881, mul_le_mul_of_nonneg_right h2 hS]

end w439130.w733592.w973880
