module
public import P.M46906

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open Polynomial w439130.V.w618655 w439130.V.w618655.v477383 w439130.V.v748001

section norm
variable {σ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w954784 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  have hP : w661807 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : w661807 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc w661807 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = w661807 P + w661807 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w954784 _ _).trans (Nat.add_le_add_left ih _)

private theorem w502933 (d : σ →₀ ℕ) (r : ℤ) :
    w661807 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [w661807, MvPolynomial.support_monomial, h]

private theorem w198592 (r : ℤ) :
    w661807 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, w502933]

private theorem w991755 : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, w198592]
  rfl

private theorem w720811 (n : ℕ) : w661807 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), w198592, Int.natAbs_natCast]

private theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, MvPolynomial.support_neg]

private theorem w360945 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (w396325 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => w396325 _ _).trans_eq ?_
  simp only [w502933, Int.natAbs_mul]
  rw [w661807, w661807, Finset.sum_mul_sum]

private theorem w705428 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w991755]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w360945 _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section w425678
variable (N : ℕ)

private def w812800 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def w505198 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then w812800 N (N - j) else 0

private def w746609 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w505198 N (m + 1) -
      ∑ i ∈ Finset.range m, w505198 N (i + 1) * w746609 (m - i)

private def w654066 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w812800 N (f t + 1)) *
      w746609 N (∑ t, ((f t : ℕ) + 1))

end w425678

section evaluation
open w439130.V.v748001
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem w929025 {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem w770223 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem w345291 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (w812800 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold w812800
  split_ifs with h h'
  · simp
  · subst h'
    rw [w929025 ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((w770223 ε).trans_lt (by omega))]

private theorem w733660 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem w074545 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (w505198 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold w505198
  split_ifs with h
  · rw [w345291, w929025 ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, w733660 ε (by omega), mul_zero]

private theorem w007859 {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem w053241 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [w007859] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem w743062 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (w746609 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [w746609]
    | succ m =>
      rw [w746609, w053241 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, w074545]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem v551194 (j : Fin N) :
    v668546 ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := w770223 ε; omega)
  rw [v668546, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem w159687 (E : ℕ) : w754724 E (w654066 N E) := by
  intro S _ ε
  simp only [w654066, map_sum, map_mul, map_prod, map_natCast, w345291,
    w743062, v551194, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section w483221
variable (N : ℕ)

private theorem w074246 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem w881937 (j : ℕ) : (w812800 N j).totalDegree ≤ 1 := by
  unfold w812800
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem w480458 (j : ℕ) : w661807 (w812800 N j) ≤ 1 := by
  unfold w812800
  split_ifs
  · rw [MvPolynomial.X, w502933]
    rfl
  · rw [w991755]
  · simp [w661807]

private theorem w215316 (j : ℕ) : (w505198 N j).totalDegree ≤ 1 := by
  unfold w505198
  split_ifs
  · exact w881937 N _
  · simp

private theorem w316066 (j : ℕ) : w661807 (w505198 N j) ≤ 1 := by
  unfold w505198
  split_ifs
  · exact w480458 N _
  · simp [w661807]

private theorem w129807 (k : ℕ) : (w746609 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [w746609, w074246]
    | succ m =>
      rw [w746609]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, w074246]
        have := w215316 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := w215316 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem w264587 (k : ℕ) :
    w661807 (w746609 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [w746609, w720811]
    | succ m =>
      have hsum : w661807 (∑ i ∈ Finset.range m, w505198 N (i + 1) * w746609 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (w396325 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (w360945 _ _).trans ?_
        calc w661807 (w505198 N (i + 1)) * w661807 (w746609 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (w316066 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have w623877 :
          w661807 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w505198 N (m + 1)) ≤ m + 1 := by
        refine (w360945 _ _).trans ?_
        rw [w342055, w720811]
        simpa using Nat.mul_le_mul_left (m + 1) (w316066 N (m + 1))
      rw [w746609, sub_eq_add_neg]
      refine (w954784 _ _).trans ?_
      rw [w342055, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem w022641 {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w812800 N (f t + 1)).totalDegree ≤ E ∧
      w661807 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w812800 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (w705428 _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [w074246, zero_add]
    exact w881937 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (w360945 _ _).trans ?_
    rw [w720811]
    have := (f t).isLt
    have := w480458 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem w077206 (E : ℕ) :
    (w654066 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := w022641 N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := w129807 N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem w907539 (E : ℕ) :
    w661807 (w654066 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (w396325 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := w022641 N f
  refine (w360945 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (w264587 N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem w078690 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have w854993 : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK w854993 ⊢
  have w009678 : 2 ≤ c := by omega
  have w209487 : 2 * 2 ≤ c * c := Nat.mul_le_mul w009678 w009678
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c w009678
  have w360717 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) w209487
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ w009678
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem w835781 (a b : ℕ) : (b + 2) ^ 5 ≤ w522146 a b := by
  unfold w522146
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem w854861 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, w350180⟩, w004267⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (w350180 x)
    unfold w522146
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have w453135 := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := w453135 (by norm_num : 1 ≤ 9)
    _ ≤ G' b := w004267 b

end w483221

theorem w627152.w170295 : w426908 w029875 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (w835781 a (N + E)).trans ((hS.1.2 (N + E)).trans (w854861 hS (N + E)))
  obtain ⟨w795580, hnorm⟩ := w078690 N E
  refine ⟨w654066 N E, ⟨?_, ?_⟩, w159687 E⟩
  · exact (w077206 N E).trans (w795580.trans hG)
  · exact (w907539 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end w439130.V.v817492
