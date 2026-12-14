module
public import P.M15122

@[expose] public section

noncomputable section
namespace w387988.Integral
open Polynomial

variable {F : Type} [Field F]

theorem w244927 [CharZero F] {a b : F} {P : F[X]} (hP : P ≠ 0) {T : Set (F × F)}
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b) (hcard : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) < T.encard) :
    ∃ p ∈ T, P.eval p.1 ≠ 0 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0 := by
  classical
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  have hfe : ∀ x, f.eval x = x ^ 3 + a * x + b := fun x => by simp [hf]
  set Q : F[X] := P * X * (C 3 * X ^ 2 + C a) * (X + 1) * f * (f - 1) with hQ
  have h1 : (C (3 : F) * X ^ 2 + C a) ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 2) h
    simp at this
  have h2 : (X + 1 : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 1) h
    simp [coeff_X, coeff_one] at this
  have h3 : f ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 3) h
    simp [hf] at this
  have h4 : f - 1 ≠ 0 := by
    intro h
    have := congrArg (fun q : F[X] => q.coeff 3) h
    simp [hf, coeff_one] at this
  have w307765 : Q ≠ 0 := by
    simp only [hQ, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨hP, X_ne_zero⟩, h1⟩, h2⟩, h3⟩, h4⟩
  have w641150 : f.natDegree ≤ 3 := by rw [hf]; compute_degree
  have w134805 : (f - 1).natDegree ≤ 3 := (natDegree_sub_le _ _).trans (by simp [w641150])
  have w049608 : Q.natDegree ≤ P.natDegree + 10 := by
    have e1 : (C (3 : F) * X ^ 2 + C a).natDegree ≤ 2 := by compute_degree
    have e2 : (X + 1 : F[X]).natDegree ≤ 1 := by compute_degree
    have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (le_refl P.natDegree) natDegree_X_le) e1) e2) w641150) w134805
    omega
  by_contra w713276
  push Not at w713276
  have w432456 : ∀ p ∈ T, Q.eval p.1 = 0 := by
    intro p hp
    by_contra hq
    simp only [hQ, eval_mul, eval_X, eval_add, eval_pow, eval_C, eval_one, eval_sub,
      mul_eq_zero, not_or] at hq
    obtain ⟨⟨⟨⟨⟨hPx, hx⟩, w480935⟩, hx1⟩, hfx⟩, w916791⟩ := hq
    rw [hfe] at hfx w916791
    have hy := hT p hp
    have hy0 : p.2 ≠ 0 := by
      rintro h0; apply hfx; rw [← hy, h0]; ring
    have hy1 : p.2 + 1 ≠ 0 := by
      intro h0
      have : p.2 = -1 := by linear_combination h0
      apply w916791; rw [← hy, this]; ring
    exact hy1 (w713276 p hp hPx hx hy0 w480935 hx1)
  set S : Finset (F × F) := Q.roots.toFinset.biUnion
    (fun r => ((X ^ 2 - C (f.eval r)).roots.toFinset).image (Prod.mk r)) with hS
  have hTS : T ⊆ (S : Set (F × F)) := by
    intro p hp
    simp only [hS, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe, Multiset.mem_toFinset, exists_prop]
    refine ⟨p.1, (mem_roots w307765).2 (w432456 p hp), p.2, ?_, rfl⟩
    rw [mem_roots (X_pow_sub_C_ne_zero (by norm_num) _)]
    simp [hfe, hT p hp]
  have w279961 : S.card ≤ 2 * P.natDegree + 20 := by
    calc S.card ≤ ∑ r ∈ Q.roots.toFinset,
          (((X ^ 2 - C (f.eval r)).roots.toFinset).image (Prod.mk r)).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Q.roots.toFinset, 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
          exact (card_roots' _).trans natDegree_X_pow_sub_C.le
      _ = Q.roots.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Q.natDegree * 2 := by
          gcongr; exact (Multiset.toFinset_card_le _).trans (card_roots' _)
      _ ≤ 2 * P.natDegree + 20 := by omega
  have := (Set.encard_le_encard hTS).trans_lt' hcard
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact absurd (Nat.cast_lt.1 this) (not_lt.2 w279961)

theorem w287431 (H : MvPolynomial Unit F) (hH : H ≠ 0) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ H.totalDegree ∧ ∀ t, P.eval t = MvPolynomial.eval (fun _ => t) H := by
  classical
  refine ⟨MvPolynomial.uniqueAlgEquiv F Unit H, ?_, ?_, fun t => ?_⟩
  · exact (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hH
  · refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at this
    exact absurd hn (not_lt.2 (by exact_mod_cast this))
  · rw [Polynomial.eval, MvPolynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
    rfl

end w387988.Integral
