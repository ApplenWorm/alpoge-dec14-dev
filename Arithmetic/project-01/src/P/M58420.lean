import Mathlib

noncomputable section

namespace w341306.w441309
open MvPolynomial Set
variable {k K ι σ : Type} [Field k] [Field K] [Algebra k K] {p : ℕ} {Y : σ → K} {o : σ}

theorem w382262 [Finite ι] (h : Y o = 1) (w902116 : IntermediateField.adjoin k (range Y) = ⊤) (g : ι → K) : ∃ (e : ℕ) (q : ι → MvPolynomial σ k) (c : K), c ≠ 0 ∧
    ∀ i, (q i).IsHomogeneous e ∧ aeval Y (q i) = c * g i := by
  classical
  have := Fintype.ofFinite ι
  have fr : ∀ i, ∃ r s : MvPolynomial σ k, aeval Y s ≠ 0 ∧ aeval Y r = aeval Y s * g i := fun i => by
    obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_range_iff k Y (g i)).1 (w902116.ge IntermediateField.mem_top)
    by_cases z : aeval Y s = 0
    · exact ⟨0, 1, by simp, by simp [e, z]⟩
    · exact ⟨r, s, z, by rw [e, mul_div_cancel₀ _ z]⟩
  choose r s s0 e using fr
  have hm : ∀ (P : MvPolynomial σ k) n, P.totalDegree ≤ n → ∃ Q : MvPolynomial σ k, Q.IsHomogeneous n ∧ aeval Y Q = aeval Y P := fun P n l =>
    ⟨∑ j ∈ Finset.range (P.totalDegree + 1), homogeneousComponent j P * X o ^ (n - j), .sum _ _ _ fun j m => by
      have t := (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow (R := k) o (n - j))
      rwa [Nat.add_sub_cancel' ((Finset.mem_range_succ_iff.1 m).trans l)] at t, by
      simp only [map_sum, map_mul, map_pow, aeval_X, h, one_pow, mul_one]
      rw [← map_sum, sum_homogeneousComponent]⟩
  choose q a b using fun i => hm ((∏ j ∈ Finset.univ.erase i, s j) * r i) _
    (Finset.le_sup (f := fun i => ((∏ j ∈ Finset.univ.erase i, s j) * r i).totalDegree) (Finset.mem_univ i))
  refine ⟨_, q, ∏ j, aeval Y (s j), Finset.prod_ne_zero_iff.2 fun j _ => s0 j, fun i => ⟨a i, ?_⟩⟩
  rw [b, map_mul, map_prod, e, ← mul_assoc, Finset.prod_erase_mul _ (fun j => aeval Y (s j)) (Finset.mem_univ i)]
theorem pull {x : ι → K} {π : σ → MvPolynomial ι k} (h : π o = 1) (hY : ∀ b, Y b = aeval x (π b)) {τ : Fin p → K} {q : Fin (p + 1) → MvPolynomial σ k} {c f : K}
    (c0 : c ≠ 0) (w085608 : f ≠ 0) (hq : ∀ i, aeval Y (q i) = c * (f * (Fin.cons 1 τ : Fin (p + 1) → K) i)) {G : MvPolynomial σ k} (w586492 : aeval Y G ≠ 0) :
    ∃ (u : MvPolynomial ι k) (w : Fin p → MvPolynomial ι k), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
      ∀ (F : Type) [Field F] [Algebra k F] (y : ι → F) (y' : σ → F), (y' = fun b => aeval y (π b)) → (∀ P : MvPolynomial ι k, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
        y' ≠ 0 ∧ (∀ P : MvPolynomial σ k, aeval Y P = 0 → aeval y' P = 0) ∧ aeval y' G ≠ 0 ∧ aeval y' (q 0) ≠ 0 ∧
          ∀ a, aeval y (w a) / aeval y u = aeval y' (q a.succ) / aeval y' (q 0) := by
  obtain rfl : Y = fun b => aeval x (π b) := _root_.funext hY
  refine ⟨aeval π (q 0 * G), fun a => aeval π (q a.succ * G), ?_, fun a => ?_, fun F _ _ y y' e on n => ?_⟩
  · rw [comp_aeval_apply, map_mul, hq]
    exact mul_ne_zero (mul_ne_zero c0 (mul_ne_zero w085608 one_ne_zero)) w586492
  · rw [comp_aeval_apply, comp_aeval_apply, map_mul, map_mul, hq, hq, Fin.cons_succ, Fin.cons_zero]
    ring
  · have t : ∀ P : MvPolynomial σ k, aeval y (aeval π P) = aeval y' P := fun P => by rw [comp_aeval_apply, e]
    rw [t, map_mul, mul_ne_zero_iff] at n
    refine ⟨fun z => one_ne_zero (α := F) ?_, fun P z => (t P).symm.trans (on _ ((comp_aeval_apply _ _ _).trans z)), n.2, n.1, fun a => ?_⟩
    · rw [← map_one (aeval y : MvPolynomial ι k →ₐ[k] F), ← h]
      exact congrFun (e.symm.trans z) o
    · rw [t, t, map_mul, map_mul, mul_div_mul_right _ _ n.2]
theorem bound {F : Type} [Field F] [NumberField F] {v : Fin (p + 1) → F} {m r N : ℕ} {B C : ℝ} {d : ℤ} (h : Height.logHeight v ≤ (1 + 1) * m * B + C * (1 + Real.log |(d : ℝ)|))
    (hB : B ≤ r * Real.log N) (a : Fin p) : Height.logHeight₁ (v a.succ / v 0) ≤ (2 * m * r + |C|) * (1 + Real.log N + Real.log |(d : ℝ)|) := by
  have l := Height.logHeight_comp_le ![a.succ, 0] v
  rw [show v ∘ ![a.succ, 0] = ![v a.succ, v 0] from _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), ← Height.logHeight₁_div_eq_logHeight] at l
  have n := Real.log_natCast_nonneg N
  have z : 0 ≤ Real.log |(d : ℝ)| := (Real.log_intCast_nonneg d).trans_eq (Real.log_abs _).symm
  have t₁ := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ (1 + 1) * m by positivity)
  have t₂ := mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg zero_le_one z)
  have t₃ : 0 ≤ 2 * m * r * (1 + Real.log |(d : ℝ)|) := by positivity
  have t₄ := mul_nonneg (abs_nonneg C) n
  linarith
end w341306.w441309
