module
public import P.M34407
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w618655
open MvPolynomial

namespace v074912

namespace v114827

open w439130.w966260.w930355 w439130.w966260.w930355.w161731

variable {τ K : Type} [Field K] (y : τ → K)

def v324270 (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem w314606 (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (v324270 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v324270]
  | add p q hp hq => simp_all [v324270]
  | mul_X p n hp => cases n <;> simp_all [v324270]

theorem w876529 (P : MvPolynomial (Option τ) ℤ) :
    v324270 y (pderiv none P) = (v324270 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v324270]
  | add p q hp hq => simp_all [v324270]
  | mul_X p n hp => cases n <;> simp_all [v324270, Derivation.leibniz] <;> ring

theorem w313189 {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ w526300 ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [w526300] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(w585398 _ i).trans ih.1, (w312832 _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem w773692 {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have w759487 : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le w759487 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end v114827

theorem w103264 : w378464 := by
  intro G G' hG E g x ⟨H, w152520, w954584, w708344⟩
  set q := v114827.v324270 E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have w190203 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr w152520)
  have w432456 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, v114827.w314606]; exact w708344
  set m := q.rootMultiplicity x with w358442
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos w190203).mpr w432456
  have w713276 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [w358442, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x w190203)
  have w575453 : m ≤ g := by
    have w795580 : m ≤ q.natDegree := by
      by_contra h
      exact w713276 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine w795580.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans w954584.1
  have w453135 : ∀ k, v114827.v324270 E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', v114827.w876529, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := v114827.w313189 none w954584 (m - 1)
    have hG' := v114827.w499395 hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((v114827.w773692 (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← v114827.w314606, w453135]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← v114827.w314606, w453135, Nat.succ_eq_add_one, hsucc]
    exact w713276

end v074912
end w439130.V.w618655
