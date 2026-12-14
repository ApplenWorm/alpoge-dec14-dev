import P.M55095
import P.M89820

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace w089809

theorem move {ι K : Type} [Field K] (P : MvPolynomial ι K) (S : ι → Finset K) (s : Finset ι)
    (hS : ∀ k ∈ s, P.totalDegree < (S k).card) (y : ι → K) (hy : MvPolynomial.eval y P ≠ 0) :
    ∃ y', MvPolynomial.eval y' P ≠ 0 ∧ (∀ k, k ∉ s → y' k = y k) ∧ ∀ k ∈ s, y' k ∈ S k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨y, hy, fun _ _ => rfl, fun k hk => absurd hk (notMem_empty k)⟩
  | insert k s hk ih =>
    obtain ⟨y', h₁, h₂, h₃⟩ := ih fun j hj => hS j (mem_insert_of_mem hj)
    let φ : ι → K[X] := fun i => if i = k then X else C (y' i)
    have ev : ∀ (z : K) (Q : MvPolynomial ι K),
        (MvPolynomial.aeval φ Q).eval z = MvPolynomial.eval (Function.update y' k z) Q := by
      intro z Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => by_cases h : i = k <;> simp [hp, φ, h]
    have dg := MvPolynomial.aeval_natDegree_le P le_rfl φ (n := 1) fun i => by
      simp only [φ]; split_ifs <;> simp
    obtain ⟨z, hz, w713276⟩ : ∃ z ∈ S k, (MvPolynomial.aeval φ P).eval z ≠ 0 := by
      by_contra hn
      push Not at hn
      have := eq_zero_of_degree_lt_of_eval_finset_eq_zero (S k) (degree_le_natDegree.trans_lt (by
        have := hS k (mem_insert_self _ _)
        exact_mod_cast (by omega : (MvPolynomial.aeval φ P).natDegree < (S k).card))) hn
      exact h₁ (by rw [← Function.update_eq_self k y', ← ev, this, eval_zero])
    refine ⟨Function.update y' k z, ev z P ▸ w713276, fun j hj => ?_, fun j hj => ?_⟩
    · rw [mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1, h₂ j hj.2]
    · rcases mem_insert.1 hj with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]; exact h₃ j hj

theorem w467409 (m1 : w064955) (r : ℕ) : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : Fin r → K[X])
    (y : Fin r ⊕ Fin r → K) (J : ℝ), Submodule.span K (Set.range g) = degreeLT K r →
    (∀ j, logHeight (fun a => (g a).eval (y j)) ≤ J) → logHeight (w336724 y) ≤ 2 * r * J + C * finrank ℚ K := by
  let cc : Equiv.Perm (Fin r ⊕ Fin r) → Equiv.Perm (Fin r) × Equiv.Perm (Fin r) → Fin r ⊕ Fin r → Fin r :=
    fun σ p j => Sum.elim p.1 p.2 (σ.symm j)
  let A : Equiv.Perm (Fin r ⊕ Fin r) × (Fin r ⊕ Fin r → Fin r) → ℚ := fun t =>
    ∑ p ∈ univ.filter (fun p => cc t.1 p = t.2), ((Equiv.Perm.sign p.1 : ℤ) : ℚ) * ((Equiv.Perm.sign p.2 : ℤ) : ℚ)
  refine ⟨Real.log (Nat.card (Fin r ⊕ Fin r → Fin r)) + logHeight A, fun K _ _ g y J hg w513829 => ?_⟩
  have mem : ∀ a, g a ∈ degreeLT K r := fun a => hg ▸ Submodule.subset_span ⟨a, rfl⟩
  let D : Matrix (Fin r) (Fin r) K := Matrix.of fun i a => (g a).coeff i
  have hD : D.det ≠ 0 := by
    have : ∀ k : Fin r, ∃ c : Fin r → K, ∑ a, c a • g a = X ^ (k : ℕ) := fun k =>
      (Submodule.mem_span_range_iff_exists_fun K).1 (by
        rw [hg, mem_degreeLT, degree_X_pow]; exact_mod_cast k.2)
    choose c hc using this
    refine Matrix.det_ne_zero_of_right_inverse (B := Matrix.of fun a k => c k a) (Matrix.ext fun i k => ?_)
    have := congrArg (fun p : K[X] => p.coeff i) (hc k)
    simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_X_pow, Fin.val_inj] at this
    simp only [Matrix.mul_apply, D, Matrix.of_apply, Matrix.one_apply, ← this, mul_comm]
  have w684590 : ∀ v : Fin r → K, (∏ i, ∏ j ∈ Ioi i, (v j - v i)) * D.det =
      ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : K) * ∏ i, (g (π i)).eval (v i) := fun v => by
    rw [← Matrix.det_vandermonde, ← Matrix.det_mul, ← Matrix.det_transpose, Matrix.det_apply']
    refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [eval_eq_sum_degreeLTEquiv (mem _)]
    simp [Matrix.mul_apply, D, degreeLTEquiv, mul_comm]
  let x : (Fin r ⊕ Fin r → Fin r) → K := fun c => ∏ j, (g (c j)).eval (y j)
  have id : (D.det * D.det) • w336724 y = fun σ => ∑ c, algebraMap ℚ K (A (σ, c)) * x c := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, w336724, mul_comm, mul_mul_mul_comm, w684590 fun i => y (σ (.inl i)),
      w684590 fun i => y (σ (.inr i)), sum_mul_sum, ← Fintype.sum_prod_type', ← sum_fiberwise univ (cc σ)]
    refine sum_congr rfl fun c _ => ?_
    simp only [A, map_sum, sum_mul, map_mul, map_intCast]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.1 hp).2, mul_mul_mul_comm]
    simp only [x, cc]
    rw [← Equiv.prod_comp σ, Fintype.prod_sum_type]
    simp
  have hx : logHeight x ≤ 2 * r * J := by
    have s : ∑ j, logHeight (fun a => (g a).eval (y j)) ≤ 2 * r * J :=
      (sum_le_sum fun j _ => w513829 j).trans (le_of_eq (by simp [two_mul]))
    refine le_trans ?_ s
    by_cases h : ∀ j, (fun a => (g a).eval (y j)) ≠ 0
    · exact (logHeight_fun_prod_eq (x := fun j a => (g a).eval (y j)) h).le
    · push Not at h
      obtain ⟨j, hj⟩ := h
      rw [show x = 0 from funext fun c => prod_eq_zero (mem_univ j) (congrFun hj _), logHeight_zero]
      exact sum_nonneg fun _ _ => logHeight_nonneg _
  have hA := m1 ℚ K _ (algebraMap ℚ K) A
  rw [finrank_self, Nat.cast_one, one_mul] at hA
  have := logHeight_linearMap_apply_le (fun t => algebraMap ℚ K (A t)) x
  rw [← id, logHeight_smul_eq_logHeight _ (mul_ne_zero hD hD), hA, totalWeight_eq_finrank] at this
  linarith

def v054026 {K : Type} [Field K] (a b c z : K) : K := (z - a) * (b - c) / ((z - c) * (b - a))

theorem w569536 {K : Type} [Field K] [NumberField K] {r q ε : ℕ} (e : (Fin q × Fin 2) ⊕ Fin ε ≃ Fin r)
    (y : Fin r ⊕ Fin r → K) (hy : Function.Injective y) :
    ∑ j, logHeight₁ (v054026 (y (.inr (e (.inl (j, 0))))) (y (.inl (e (.inl (j, 1))))) (y (.inr (e (.inl (j, 1)))))
      (y (.inl (e (.inl (j, 0)))))) ≤ logHeight (w293616 y) := by
  let σ : (Fin q → Fin 2) → Equiv.Perm (Fin r ⊕ Fin r) := fun s => Equiv.sumCongr (Equiv.refl _)
    (e.permCongr (Equiv.sumCongr (Equiv.prodCongrRight fun j => Equiv.swap 0 (s j)) (Equiv.refl _)))
  have ne : ∀ i i', y (.inl i) - y (.inr i') ≠ 0 := fun i i' => sub_ne_zero.2 fun h => Sum.inl_ne_inr (hy h)
  let x : Fin q → Fin 2 → K := fun j =>
    ![(y (.inl (e (.inl (j, 0)))) - y (.inr (e (.inl (j, 0))))) * (y (.inl (e (.inl (j, 1)))) - y (.inr (e (.inl (j, 1))))),
      (y (.inl (e (.inl (j, 0)))) - y (.inr (e (.inl (j, 1))))) * (y (.inl (e (.inl (j, 1)))) - y (.inr (e (.inl (j, 0)))))]
  have id : w293616 y ∘ σ = (∏ k, (y (.inl (e (.inr k))) - y (.inr (e (.inr k))))) • fun s => ∏ j, x j (s j) := by
    funext s
    rw [Function.comp_apply, w293616, ← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    · simp [σ]
    · refine prod_congr rfl fun j _ => ?_
      have : s j = 0 ∨ s j = 1 := by omega
      rcases this with h | h <;> simp [σ, x, h]
  refine le_trans (le_of_eq ?_) (logHeight_comp_le σ (w293616 y))
  rw [id, logHeight_smul_eq_logHeight _ (prod_ne_zero_iff.2 fun k _ => ne _ _),
    logHeight_fun_prod_eq fun j h => mul_ne_zero (ne _ _) (ne _ _) (congrFun h 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [v054026, Height.logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight _ (mul_ne_zero
    (ne (e (.inl (j, 0))) (e (.inl (j, 1)))) (ne (e (.inl (j, 1))) (e (.inl (j, 0)))))]
  congr 1
  funext i
  fin_cases i
  · exact mul_div_cancel₀ _ (mul_ne_zero (ne _ _) (ne _ _))
  · exact mul_one _

theorem w266498 (C : ℝ) (B : ℕ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (K : Type) [Field K] [NumberField K],
    0 ≤ Real.log |(discr K : ℝ)| ∧ C * Real.log (2 * (finrank ℚ K : ℝ)) ^ B *
      (1 + Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ C' * (1 + Real.log |(discr K : ℝ)|) := by
  refine ⟨|C| * (2 * B.factorial) * 5, by positivity, fun K _ _ => ?_⟩
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  have w763331 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w702372 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ)) := Real.log_nonneg (by linarith)
  have a := Real.pow_div_factorial_le_exp _ w702372 B
  rw [Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at a
  have b : (finrank ℚ K : ℝ) ≤ 4 * (1 + Real.log |(discr K : ℝ)|) := by
    by_cases h : 1 < finrank ℚ K
    · have k := abs_discr_ge (K := K) h
      have k' : (2 : ℝ) ^ finrank ℚ K ≤ 2 ^ 2 * |(discr K : ℝ)| := by
        have : (2 : ℝ) ^ finrank ℚ K ≤ (3 * Real.pi / 4) ^ finrank ℚ K :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.pi_gt_three]) _
        push_cast at k
        linarith [abs_nonneg (discr K : ℝ)]
      have := Real.log_le_log (by positivity) k'
      rw [Real.log_mul (by norm_num) (by exact_mod_cast abs_ne_zero.2 (discr_ne_zero K)), Real.log_pow, Real.log_pow] at this
      push_cast at this
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    · have : (finrank ℚ K : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
      linarith
  refine ⟨w763331, ?_⟩
  calc _ ≤ |C| * (2 * finrank ℚ K * B.factorial) * (1 + Real.log |(discr K : ℝ)| / finrank ℚ K) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) a (by positivity) (abs_nonneg C)) (by positivity)
    _ = |C| * (2 * B.factorial) * (finrank ℚ K + Real.log |(discr K : ℝ)|) := by field_simp
    _ ≤ |C| * (2 * B.factorial) * (5 * (1 + Real.log |(discr K : ℝ)|)) := by gcongr; linarith
    _ = _ := by ring

end w089809

end w018216.v568754
