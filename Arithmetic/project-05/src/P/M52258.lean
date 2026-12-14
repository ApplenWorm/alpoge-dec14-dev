module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

section Norm

variable {σ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w572046 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w661807 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (support_add (p := P) (q := Q)),
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private theorem w502933 (m : σ →₀ ℕ) (c : ℤ) : w661807 (monomial m c) = c.natAbs := by
  classical
  rw [w572046 support_monomial_subset, Finset.sum_singleton]
  simp

private theorem w027250 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem w474258 {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem w424286 (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      w661807 (pderiv i P) ≤ w661807 P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := w474258 hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (w396325 _ _).trans ?_
    calc ∑ m ∈ P.support, w661807 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [w502933, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((w027250 m i).trans (le_totalDegree hm))
      _ = w661807 P * P.totalDegree := by rw [w661807, Finset.sum_mul]

private theorem w374053 (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      w661807 ((pderiv i)^[j] P) ≤ w661807 P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := w424286 i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def w355305 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem w555646 (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (w355305 y P) = w355305 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w355305]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [w355305, Derivation.leibniz, hp] at * <;> ring

private theorem w250570 (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (w355305 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w355305]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [w355305, hp] at *

private theorem w509246 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (w355305 y) := by
  have h : w355305 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [w355305, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem w719369 (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (w355305 y P) = w355305 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      w555646]

end Root

private theorem w263518 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, hG⟩, w571671⟩ := hL
  have w424931 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG b))
  have w547274 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact w424931 _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (w571671 g)
    rw [Function.iterate_succ_apply]
    exact w547274 98 (G g)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG g]

theorem w103264 : w378464 := by
  intro G G' hL E g x ⟨H, w152520, w954584, w708344⟩
  set q := w355305 E.y H
  have hq : q ≠ 0 := fun h => w152520 (w509246 E.indep (h.trans (map_zero _).symm))
  have w453135 : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[j] H) := fun j => by
    rw [w719369, w250570]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, w250570]; exact w708344)
  have w585416 : aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← w453135, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨w795580, hnorm⟩ := w374053 none H (m - 1)
  have w575453 : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := w954584.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at w585416
    exact w585416 rfl
  have hsize := w263518 hL g
  refine ⟨(pderiv none)^[m - 1] H, ⟨by have := w954584.1; omega, ?_⟩, ?_, by rwa [← hsucc]⟩
  · change w661807 _ ≤ _
    calc w661807 ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul w954584.2 ?_)
          exact (Nat.pow_le_pow_left w954584.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) hsize
  · rw [← w453135]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end w439130.V.w618655.v074912
