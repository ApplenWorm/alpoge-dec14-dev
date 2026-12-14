module

public import P.M06834
public import P.M41945

@[expose] public section

noncomputable section

namespace w920300.w403676.w842836

open w357961 w357961.v746865 Matrix Polynomial

variable {A : v746865} {k : ℕ}

theorem w453700 (c : ℤ) (f' p : ℤ[X]) {N : ℕ} (hp : p.natDegree < N) (i : ℕ) :
    ∑ n : Fin N, ((Polynomial.X + C c) ^ (n : ℕ) * f').coeff i * p.coeff n = (taylor c p * f').coeff i := by
  conv_rhs => rw [p.as_sum_range' N hp]
  rw [map_sum, Finset.sum_mul, finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun n => (taylor c (monomial n (p.coeff n)) * f').coeff i) N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [taylor_monomial, mul_assoc, coeff_C_mul, mul_comm]

theorem w335902 (F : w831772 A k) (c : ℤ) (w : Fin k) :
    taylor c (F.w313477 w) = ∏ u ∈ Finset.univ.erase w, (Polynomial.X + C (c - F.node u)) := by
  rw [taylor_apply, w831772.w313477, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem w919626 (F : w831772 A k) (w : Fin k) : (F.w313477 w).natDegree ≤ k - 1 := by
  unfold w831772.w313477
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => natDegree_X_sub_C_le (F.node u)).trans ?_
  simp [Finset.card_erase_of_mem]

theorem w380188 (F : w831772 A k) (j : Fin (2 * F.w669257)) (w : Fin k) :
    ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.w313477 w ^ (2 * F.w669257)).natDegree < k * (2 * F.w669257) := by
  have h2 : ((Polynomial.X - C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]
  have h3 : (F.w313477 w ^ (2 * F.w669257)).natDegree ≤ 2 * F.w669257 * (k - 1) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (w919626 F w))
  have hj := j.isLt
  have e : k * (2 * F.w669257) = 2 * F.w669257 * (k - 1) + 2 * F.w669257 := by
    have := F.two_le
    calc k * (2 * F.w669257) = (k - 1 + 1) * (2 * F.w669257) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by ring
  calc _ ≤ _ := natDegree_mul_le
    _ ≤ (j : ℕ) + 2 * F.w669257 * (k - 1) := add_le_add h2 h3
    _ < k * (2 * F.w669257) := by rw [e]; linarith

theorem w572589 (F : w831772 A k) (v : Fin k) :
    ∃ Q : Matrix (Fin (2 * F.w669257)) (Fin (k * (2 * F.w669257))) ℤ,
      Q * F.v139598 = (F.w739387 v ^ (2 * (2 * F.w669257))) • w996693 ℤ (fun i : Fin (2 * F.w669257) => (i, v)) := by
  obtain ⟨f', hf'⟩ := w920300.w403676.w471872 (σ := ↥(Finset.univ.erase v))
    (fun u => F.node v - F.node u)
    (fun u => sub_ne_zero.mpr fun h => (Finset.mem_erase.mp u.2).1 (F.inj h).symm)
    (fun _ => 2 * F.w669257) (2 * F.w669257)
  refine ⟨Matrix.of fun i n => ((Polynomial.X + C (F.node v)) ^ (n : ℕ) * f').coeff i, ?_⟩
  ext i ⟨j, w⟩
  have hi := i.isLt
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, w831772.v139598]
  rw [w453700 _ _ _ (w380188 F j w)]
  by_cases hw : w = v
  · subst hw
    simp only [Matrix.smul_apply, w996693, smul_eq_mul, Prod.mk.injEq, and_true, mul_ite, mul_one,
      mul_zero]
    have hT : taylor (F.node w) ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.w313477 w ^ (2 * F.w669257)) =
        Polynomial.X ^ (j : ℕ) * ∏ s : ↥(Finset.univ.erase w), (Polynomial.X + C (F.node w - F.node s)) ^ (2 * F.w669257) := by
      rw [taylor_mul, taylor_pow, taylor_pow, w335902, map_sub, taylor_X, taylor_C,
        add_sub_cancel_right, Finset.prod_pow]
      congr 2
      exact Finset.prod_subtype _ (fun _ => Iff.rfl) _
    have hdisc : F.w739387 w = ∏ u ∈ Finset.univ.erase w, (F.node w - F.node u) := by
      simp [w831772.w739387, w831772.w313477, eval_prod]
    have w728137 : ∏ s : ↥(Finset.univ.erase w), (F.node w - F.node s) ^ (2 * F.w669257 + 2 * F.w669257) =
        F.w739387 w ^ (2 * (2 * F.w669257)) := by
      have hs : ∏ s : ↥(Finset.univ.erase w), (F.node w - F.node s) =
          ∏ u ∈ Finset.univ.erase w, (F.node w - F.node u) :=
        (Finset.prod_subtype (Finset.univ.erase w) (fun _ => Iff.rfl) fun u => F.node w - F.node u).symm
      rw [Finset.prod_pow, hs, ← hdisc]
      ring
    rw [hT, mul_assoc, coeff_X_pow_mul']
    by_cases hji : j = i
    · subst hji
      rw [if_pos le_rfl, Nat.sub_self, hf' 0 (by omega), if_pos rfl, if_pos rfl, w728137]
    · rw [if_neg hji]
      split_ifs with hle
      · rw [hf' _ (by omega), if_neg]
        intro h
        exact hji (Fin.ext (by omega))
      · rfl
  · simp only [Matrix.smul_apply, w996693, smul_eq_mul, Prod.mk.injEq, hw, and_false, ite_false,
      mul_zero]
    have hX : (Polynomial.X : ℤ[X]) ∣ taylor (F.node v) (F.w313477 w) := by
      rw [w335902]
      have w573381 : v ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨Ne.symm hw, Finset.mem_univ _⟩
      calc (Polynomial.X : ℤ[X]) = Polynomial.X + C (F.node v - F.node v) := by
            rw [sub_self, map_zero, add_zero]
        _ ∣ _ := Finset.dvd_prod_of_mem (fun u => Polynomial.X + C (F.node v - F.node u)) w573381
    have hdvd : (Polynomial.X : ℤ[X]) ^ (2 * F.w669257) ∣
        taylor (F.node v) ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.w313477 w ^ (2 * F.w669257)) * f' := by
      rw [taylor_mul, taylor_pow, taylor_pow]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hX _) _) _
    exact X_pow_dvd_iff.mp hdvd i hi

end w920300.w403676.w842836
