import Mathlib
import P.M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G

namespace w688363

open MvPolynomial

variable {σ τ : Type}

theorem w119891 (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : w061632 f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold w061632
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem w932969 (f g : MvPolynomial σ ℤ) : w061632 (f + g) ≤ w061632 f + w061632 g := by
  classical
  rw [w119891 (f + g) (f.support ∪ g.support) support_add,
    w119891 f (f.support ∪ g.support) Finset.subset_union_left,
    w119891 g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem w746574 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w061632 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w061632 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w061632]
  | insert a s w994966 ih =>
    rw [Finset.sum_insert w994966, Finset.sum_insert w994966]
    exact (w932969 _ _).trans (Nat.add_le_add_left ih _)

theorem w594352 (m : σ →₀ ℕ) (c : ℤ) : w061632 (monomial m c) = c.natAbs := by
  classical
  rw [w119891 _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem w311333 (f g : MvPolynomial σ ℤ) : w061632 (f * g) ≤ w061632 f * w061632 g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (w746574 _ _).trans ?_
  unfold w061632
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w746574 _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [w594352, Int.natAbs_mul]

theorem w127187 : w061632 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, w594352]
  rfl

theorem w249352 (c : ℤ) : w061632 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, w594352]

theorem w711681 (f : MvPolynomial σ ℤ) (n : ℕ) : w061632 (f ^ n) ≤ w061632 f ^ n := by
  induction n with
  | zero => simpa using (w127187 (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w311333 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w198801 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w061632 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w061632 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w127187 (σ := σ))
  | insert a s w994966 ih =>
    rw [Finset.prod_insert w994966, Finset.prod_insert w994966]
    exact (w311333 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w414804 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem w418615 (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end w688363

open MvPolynomial w688363

theorem w527606 : w314205 := by
  intro σ ι s f
  exact ⟨w746574 s f, totalDegree_finsetSum s f⟩

theorem w751437 : w674995 := by
  intro σ f g
  exact ⟨w311333 f g, totalDegree_mul f g⟩

theorem w338205 : w415489 := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(w746574 _ _).trans ?_, ?_⟩
  · rw [show w061632 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [w594352, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((w414804 m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((w418615 m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem w836432 : w860577 := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM w605702 => (w746574 _ _).trans ?_, fun w795580 => ?_⟩
  · rw [show w061632 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (w311333 _ _).trans ?_
    rw [w249352]
    refine Nat.mul_le_mul_left _ ?_
    calc w061632 (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, w061632 (lam i ^ m i) := w198801 _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (w711681 _ _).trans (Nat.pow_le_pow_left (w605702 i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (w795580 i))
      _ ≤ f.totalDegree := le_totalDegree hm

end w733392.G
