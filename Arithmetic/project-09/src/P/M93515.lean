import P.M67267

noncomputable section
namespace w439130.v861911.w428741
open MvPolynomial

namespace w200804

variable {F σ : Type} [Field F] (v : AbsoluteValue F ℝ)

def w681076 (p : MvPolynomial σ F) : ℝ := ∑ μ ∈ p.support, v (p.coeff μ)

theorem w957814 (p : MvPolynomial σ F) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    w681076 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

theorem w270201 (p : MvPolynomial σ F) : 0 ≤ w681076 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

theorem w147728 (p : MvPolynomial σ F) (γ : σ →₀ ℕ) : v (p.coeff γ) ≤ w681076 v p := by
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum (f := fun μ => v (p.coeff μ)) (fun _ _ => v.nonneg _) hγ
  · rw [notMem_support_iff.mp hγ, map_zero]
    exact w270201 v p

theorem w603815 (p q : MvPolynomial σ F) : w681076 v (p + q) ≤ w681076 v p + w681076 v q := by
  classical
  rw [w957814 v (p + q) support_add,
    w957814 v p Finset.subset_union_left,
    w957814 v q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact v.add_le _ _

theorem w129303 (a : σ →₀ ℕ) (c : F) (q : MvPolynomial σ F) :
    w681076 v (monomial a c * q) = v c * w681076 v q := by
  classical
  have hsub : (monomial a c * q).support ⊆ q.support.image (a + ·) := by
    intro μ hμ
    rw [mem_support_iff, coeff_monomial_mul'] at hμ
    split_ifs at hμ with hle
    · refine Finset.mem_image.mpr ⟨μ - a, mem_support_iff.mpr (right_ne_zero_of_mul hμ), ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact absurd rfl hμ
  rw [w957814 v _ hsub, Finset.sum_image fun x _ y _ h => add_left_cancel h, w681076,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial_mul, map_mul]

theorem w034971 (p q : MvPolynomial σ F) : w681076 v (p * q) ≤ w681076 v p * w681076 v q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive (w681076 v) (by simp [w681076]) (w603815 v) _ _).trans ?_
  rw [w681076, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => w129303 v μ _ q)

theorem w808849 : w681076 v (1 : MvPolynomial σ F) = 1 := by
  classical
  rw [← C_1, w681076, support_C]
  simp

theorem w487477 (j : σ) (k : ℕ) : w681076 v ((X j : MvPolynomial σ F) ^ k) = 1 := by
  rw [X_pow_eq_monomial, ← mul_one (monomial _ _), w129303, w808849, map_one, one_mul]

theorem w294223 (p : MvPolynomial σ F) (k : ℕ) : w681076 v (p ^ k) ≤ w681076 v p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, w808849]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w034971 v _ _).trans (mul_le_mul_of_nonneg_right ih (w270201 v p))

theorem w092095 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ F) :
    w681076 v (∏ i ∈ s, g i) ≤ ∏ i ∈ s, w681076 v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w808849]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (w034971 v _ _).trans (mul_le_mul_of_nonneg_left ih (w270201 v _))

theorem w797177 {r n : ℕ} (p : MvPolynomial (Fin r) F) (hp : p.totalDegree ≤ n) :
    p.support.card ≤ (n + 1) ^ r := by
  classical
  have h := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin r => Finset.range (n + 1))
    (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ)) (fun μ hμ => ?_) (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset_const, Finset.card_range] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hp
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

theorem w875215 {r n : ℕ} (p : MvPolynomial (Fin r) F) (A : ℝ) (hA : 0 ≤ A) (hp : p.totalDegree ≤ n)
    (hc : ∀ γ, v (p.coeff γ) ≤ A) : w681076 v p ≤ (n + 1) ^ r * A := by
  refine (Finset.sum_le_card_nsmul _ _ A fun μ _ => hc μ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w797177 p hp) hA

end w200804

open w200804 in
theorem w150820 : w200804 := by
  intro F _ v r n f j A hA w795580 hc γ col
  set B : ℝ := (n + 1) ^ r * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * w177551 r n := by
    refine (Finset.sum_le_card_nsmul _ _ (w177551 r n) fun i _ => Nat.lt_succ_iff.mp (col.1 i).is_lt).trans ?_
    simp
  refine (w147728 v _ _).trans ?_
  refine (w034971 v _ _).trans ?_
  rw [w487477, mul_one]
  refine (w092095 v _ _).trans ?_
  calc ∏ i, w681076 v (f i ^ (col.1 i : ℕ)) ≤ ∏ i, B ^ (col.1 i : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => w270201 v _) fun i _ =>
          (w294223 v _ _).trans (pow_le_pow_left₀ (w270201 v _)
            (w875215 v _ A (by linarith) (w795580 i) (hc i)) _)
    _ = B ^ ∑ i, (col.1 i : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (r * w177551 r n) := pow_le_pow_right₀ hB hsum

end w439130.v861911.w428741
