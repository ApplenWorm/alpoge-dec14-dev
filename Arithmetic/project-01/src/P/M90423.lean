import Mathlib

set_option autoImplicit false
noncomputable section
namespace w341306.w618655.v739701
open MvPolynomial
variable {ι : Type} {b : ℕ}

def ex (w : Fin b → Option ι) : ι →₀ ℕ := ∑ j, (w j).elim 0 fun i => Finsupp.single i 1

lemma w222876 (o : Option ι) (w : Fin b → Option ι) :
    ex (Fin.cons o w : Fin (b + 1) → Option ι) = (o.elim 0 fun i => Finsupp.single i 1) + ex w := by
  simp [ex, Fin.sum_univ_succ]

lemma v333374 (c : ℤ) (w : Fin b → Option ι) : (C c * ∏ j, (w j).elim 1 X : MvPolynomial ι ℤ) = monomial (ex w) c := by
  rw [ex, monomial_sum_index]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases w j <;> rfl

lemma w130618 (w : Fin b → Option ι) : (ex w).degree ≤ b := by
  rw [ex, map_sum]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
  cases w j <;> simp

lemma w927606 (b : ℕ) (α : ι →₀ ℕ) (h : α.degree ≤ b) : ∃ w : Fin b → Option ι, ex w = α := by
  induction b generalizing α with
  | zero => exact ⟨fun _ => none, by rw [(Finsupp.degree_eq_zero_iff α).1 (Nat.le_zero.1 h)]; simp [ex]⟩
  | succ b ih =>
    by_cases z : α = 0
    · exact ⟨fun _ => none, by rw [z]; simp [ex]⟩
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 z
      obtain ⟨β, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi) : Finsupp.single i 1 ≤ α)
      rw [map_add, Finsupp.degree_single] at h
      obtain ⟨w, rfl⟩ := ih β (by omega)
      exact ⟨Fin.cons (some i) w, w222876 _ _⟩

variable [Fintype ι]

lemma small (P : MvPolynomial ι ℤ) (d : P.totalDegree ≤ b) (c : ∀ α, (P.coeff α).natAbs ≤ b) :
    ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = ∑ w, monomial (ex w) (a w) := by
  classical
  refine ⟨fun w => if Function.invFun ex (ex w) = w then P.coeff (ex w) else 0, fun w => ?_, MvPolynomial.ext _ _ fun α => ?_⟩
  · show Int.natAbs (if _ then _ else _) ≤ b
    split_ifs
    · exact c _
    · exact Nat.zero_le _
  · simp only [coeff_sum, coeff_monomial]
    by_cases h : ∃ w : Fin b → Option ι, ex w = α
    · have e := Function.invFun_eq h
      rw [Finset.sum_eq_single (Function.invFun ex α)]
      · simp [e]
      · intro w _ n
        split_ifs with h1 h2
        · exact absurd (h1 ▸ h2.symm) n
        · rfl
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun w _ => if_neg fun e => h ⟨w, e⟩]
      exact by_contra fun n => h (w927606 b α ((le_totalDegree (mem_support_iff.2 n)).trans d))

lemma v791119 (a : (Fin b → Option ι) → ℤ) (h : ∀ w, (a w).natAbs ≤ b) : ∃ a' : (Fin (b + 1) → Option ι) → ℤ,
    (∀ w, (a' w).natAbs ≤ b + 1) ∧ (∑ w, monomial (ex w) (a w) : MvPolynomial ι ℤ) = ∑ w, monomial (ex w) (a' w) := by
  classical
  refine ⟨fun w => if w 0 = none then a (Fin.tail w) else 0, fun w => ?_,
    Fintype.sum_of_injective (fun w : Fin b → Option ι => (Fin.cons none w : Fin (b + 1) → Option ι))
      (Fin.cons_right_injective (α := fun _ => Option ι) none) _ _
      (fun w n => ?_) fun w => ?_⟩
  · show Int.natAbs (if _ then _ else _) ≤ b + 1
    split_ifs
    · exact (h _).trans (Nat.le_succ b)
    · exact Nat.zero_le _
  · have : w 0 ≠ none := fun e => n ⟨Fin.tail w, (congrArg (fun o => (Fin.cons o (Fin.tail w) : Fin (b + 1) → Option ι)) e.symm).trans
      (Fin.cons_self_tail w)⟩
    simp [this]
  · simp [w222876]

lemma v957260 (a : (Fin b → Option ι) → ℤ) : (∑ w, monomial (ex w) (a w) : MvPolynomial ι ℤ).totalDegree ≤ b :=
  totalDegree_finsetSum_le fun w _ => (totalDegree_monomial_le _ _).trans (w130618 w)

lemma v725453 (a : (Fin b → Option ι) → ℤ) (h : ∀ w, (a w).natAbs ≤ b) (s : Finset (ι →₀ ℕ)) :
    ∑ α ∈ s, ((∑ w, monomial (ex w) (a w) : MvPolynomial ι ℤ).coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b := by
  classical
  simp only [coeff_sum, coeff_monomial]
  refine (Finset.sum_le_sum fun α _ => Int.natAbs_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ b fun w _ => ?_).trans (le_of_eq ?_)
  · simp only [apply_ite Int.natAbs, Int.natAbs_zero, Finset.sum_ite_eq]
    split_ifs
    · exact h w
    · exact Nat.zero_le _
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, smul_eq_mul, mul_comm]

end w341306.w618655.v739701
