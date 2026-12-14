module
public import P.M77324

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset

private def w761631 (g : ℤ[X]) : ℤ := ∑ i ∈ g.support, |g.coeff i|

private lemma w573052 (g : ℤ[X]) {s : Finset ℕ} (h : g.support ⊆ s) :
    w761631 g = ∑ i ∈ s, |g.coeff i| := by
  unfold w761631
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma w902713 (g : ℤ[X]) : 0 ≤ w761631 g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma w555248 (n : ℕ) (a : ℤ) : w761631 (monomial n a) = |a| := by
  rw [w573052 _ (support_monomial_subset n a), Finset.sum_singleton,
    coeff_monomial_same]

private lemma w804425 (g h : ℤ[X]) :
    w761631 (g + h) ≤ w761631 g + w761631 h := by
  classical
  rw [w573052 _ (support_add (p := g) (q := h)),
    w573052 g Finset.subset_union_left,
    w573052 h Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

private lemma w155523 {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    w761631 (∑ k ∈ t, F k) ≤ ∑ k ∈ t, w761631 (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w761631]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w804425 _ _).trans (by linarith)

private lemma w360082 (g h : ℤ[X]) :
    w761631 (g * h) ≤ w761631 g * w761631 h := by
  rw [mul_eq_sum_sum]
  refine (w155523 _ _).trans ?_
  rw [w761631, w761631, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (w155523 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w555248, abs_mul]

private lemma w961743 (g : ℤ[X]) (n : ℕ) :
    w761631 (g ^ n) ≤ w761631 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, w555248, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w360082 _ _).trans
      (mul_le_mul_of_nonneg_right ih (w902713 g))

private lemma w191456 (J : ℕ) (F : ℕ → ℤ[X]) :
    w761631 (∏ i ∈ range J, F i) ≤ ∏ i ∈ range J, w761631 (F i) := by
  induction J with
  | zero => rw [prod_range_zero, prod_range_zero, ← C_1, ← monomial_zero_left,
      w555248, abs_one]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (w360082 _ _).trans
      (mul_le_mul_of_nonneg_right ih (w902713 _))

private lemma w052374 (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {c : ℤ} (hc : 0 ≤ c) :
    w761631 (f.comp (X + C c)) ≤ (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by
  have hXC : w761631 (X + C c) ≤ 1 + c := by
    refine (w804425 _ _).trans (le_of_eq ?_)
    rw [← monomial_one_one_eq_X, ← monomial_zero_left, w555248,
      w555248, abs_one, abs_of_nonneg hc]
  have h1 : (1 : ℤ) ≤ 1 + c := by linarith
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (w155523 _ _).trans ?_
  calc ∑ j ∈ f.support, w761631 (C (f.coeff j) * (X + C c) ^ j)
      ≤ ∑ j ∈ f.support, (H : ℤ) * (1 + c) ^ f.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (w360082 _ _).trans ?_
        rw [← monomial_zero_left, w555248]
        refine mul_le_mul (hf j) ?_ (w902713 _) (Nat.cast_nonneg _)
        exact ((w961743 _ _).trans
          (pow_le_pow_left₀ (w902713 _) hXC j)).trans
          (pow_le_pow_right₀ h1 (le_natDegree_of_mem_supp j hj))
    _ = (f.support.card : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natDegree + 1 : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
        rw [card_range] at this
        exact_mod_cast this
    _ = (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by ring

private lemma w502477 (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) :
    f.comp (X + C c) ≠ 0 ∧ (f.comp (X + C c)).natDegree = f.natDegree := by
  refine ⟨fun h => ?_, by rw [natDegree_comp, natDegree_X_add_C, mul_one]⟩
  have hlc := leadingCoeff_comp (p := f) (q := X + C c) (by rw [natDegree_X_add_C]; omega)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hlc
  exact leadingCoeff_ne_zero.mpr hf hlc.symm

theorem w871392 : w078378 := by
  intro f H J l hf hH
  have w795580 : (w288471 f J l).natDegree = J * f.natDegree := by
    unfold w288471
    rw [natDegree_prod _ _ fun i _ => (w502477 f hf _).1]
    simp_rw [(w502477 f hf _).2]
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨w795580, ?_⟩
  have hsum : ∑ i ∈ range (J * f.natDegree + 1), |((w288471 f J l).coeff i : ℝ)| =
      ((w761631 (w288471 f J l) : ℤ) : ℝ) := by
    rw [w573052 _ (w795580 ▸ supp_subset_range_natDegree_succ), Int.cast_sum]
    simp_rw [Int.cast_abs]
  rw [hsum]
  have hbound :
      w761631 (w288471 f J l) ≤ (w055550 f.natDegree H J l : ℤ) := by
    unfold w288471 w055550
    refine (w191456 _ _).trans ?_
    calc ∏ i ∈ range J, w761631 (f.comp (X + C ((i * l : ℕ) : ℤ)))
        ≤ ∏ _i ∈ range J,
            ((f.natDegree + 1) * H * ((J * l : ℕ) + 1) ^ f.natDegree : ℤ) := by
          refine Finset.prod_le_prod₀ (fun i _ => w902713 _) fun i hi => ?_
          refine (w052374 f H hH (Nat.cast_nonneg _)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm (1 : ℤ)]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : i * l ≤ J * l := Nat.mul_le_mul_right _ (mem_range.mp hi).le
          have : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      _ = _ := by rw [prod_const, card_range]; push_cast; ring
  exact_mod_cast hbound

end w387988.w703637
