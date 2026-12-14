module

public import P.M83759
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace w920300.w403676.w618940

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w587591 (m : ℕ) : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (2 * F.w669257) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def w155258 (m : ℕ) : Matrix (Fin (2 * F.w669257) × Fin k) (Fin (2 * F.w669257) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def w447979 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.w669257) × Fin k) ℤ :=
  Matrix.of fun w957165 w112507 => if w957165.2 = w112507.2 ∧ m ≤ (w112507.1 : ℕ) then
    (((F.w313477 w957165.2).comp (Polynomial.X + Polynomial.C (F.node w957165.2))) ^ (2 * F.w669257 - m) *
      (Polynomial.X : ℤ[X]) ^ ((w112507.1 : ℕ) - m)).coeff w957165.1 else 0

def w644557 (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem w437167 (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    w644557 Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [w644557, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem w904380 (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← w437167]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, w437167, smul_eq_mul, mul_comm]

theorem w643533 : F.w237008.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem w229777 (v : Fin k) : F.w237008 = (Polynomial.X - Polynomial.C (F.node v)) * F.w313477 v := by
  rw [w831772.w237008, w831772.w313477]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem w354803 (j' : Fin (2 * F.w669257)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.w313477 v' ^ (2 * F.w669257)).natDegree <
      k * (2 * F.w669257) := by
  have hPi : (F.w313477 v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.w313477 v' ^ (2 * F.w669257)).natDegree ≤ 2 * F.w669257 * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have w578897 : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.w669257 * (k - 1) + 2 * F.w669257 = k * (2 * F.w669257) := e0 _ _ w578897
  have hj : (j' : ℕ) < 2 * F.w669257 := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.w669257 * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.w669257) := by rw [← e, add_comm (2 * F.w669257 * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem w023329 {b m : ℕ} (h : m + b ≤ 2 * F.w669257) :
    w808617.w544013 F b m * F.v139598 * w155258 F m = w447979 F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [w155258, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [w808617.w544013, w831772.v139598, w447979, Matrix.of_apply]
  rw [w904380 _ _ _ _ (w354803 F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.w669257 := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.w313477 v' ^ (2 * F.w669257) =
        F.w237008 ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.w313477 v' ^ (2 * F.w669257 - m)) := by
      rw [w229777 F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.w313477 v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((w643533 F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases w573381 : v = v'
    · subst w573381
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg w573381]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.w313477 v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [w831772.w313477, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨w573381, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have w246939 : (j : ℕ) < 2 * F.w669257 - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.w669257 - m) * B) =
          Polynomial.X ^ (2 * F.w669257 - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end w920300.w403676.w618940
