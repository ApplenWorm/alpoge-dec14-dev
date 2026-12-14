import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.M
open Polynomial Height Module

section Indep
variable {L : Type} [Field L]

theorem w693402 (P Q : L[X]) (hP : P ≠ 0) (hcop : IsCoprime P Q) :
    ∀ (k : ℕ) (B : Fin (k + 1) → L[X]), (∀ a, (B a).degree < P.degree) →
      ∑ a : Fin (k + 1), B a * P ^ (a : ℕ) * Q ^ (k - a) = 0 → ∀ a, B a = 0 := by
  intro k
  induction k with
  | zero =>
    intro B _ h a
    fin_cases a
    simpa using h
  | succ k ih =>
    intro B w795580 h
    have w220781 : ∀ j : Fin (k + 1), B j.succ * P ^ ((j.succ : ℕ)) * Q ^ (k + 1 - (j.succ : ℕ))
        = P * (B j.succ * P ^ (j : ℕ) * Q ^ (k - j)) := by
      intro j
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl (fun j _ => w220781 j), ← Finset.mul_sum] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero] at h
    have hdvd : P ∣ B 0 * Q ^ (k + 1) := by
      have e : B 0 * Q ^ (k + 1) = -(P * ∑ j : Fin (k + 1), B j.succ * P ^ (j : ℕ) * Q ^ (k - j)) :=
        eq_neg_of_add_eq_zero_left h
      rw [e]
      exact (dvd_mul_right _ _).neg_right
    have h0 : B 0 = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt (hcop.pow_right.dvd_of_dvd_mul_right hdvd) (w795580 0)
    have hs : ∑ j : Fin (k + 1), B j.succ * P ^ (j : ℕ) * Q ^ (k - j) = 0 := by
      rw [h0, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hP
    have hsucc := ih (fun j => B j.succ) (fun j => w795580 _) hs
    intro a
    exact Fin.cases h0 (fun j => hsucc j) a

def w002935 (P Q : L[X]) (n : ℕ) (w085426 : Fin n × Fin n) : L[X] :=
  P ^ (w085426.1 : ℕ) * Q ^ (n - 1 - w085426.1) * X ^ (w085426.2 : ℕ)

theorem w700237 (P Q : L[X]) (n : ℕ) (hn : 1 ≤ n) (hcop : IsCoprime P Q)
    (w513159 : P.natDegree ≤ n) (w308868 : Q.natDegree ≤ n) (htop : P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0) :
    LinearIndependent L (w002935 P Q n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have w327331 : ∀ a : Fin (k + 1),
      (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    intro a
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [mem_degreeLT]
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast b.isLt
  have hsum : ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)) * P ^ (a : ℕ) *
      Q ^ (k - a) = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w002935, smul_eq_C_mul, Nat.add_sub_cancel]
    ring
  have hB0 : ∀ a : Fin (k + 1), ∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ) = 0 := by
    rcases htop with h | h
    · have w773064 : P.natDegree = k + 1 := le_antisymm w513159 (le_natDegree_of_ne_zero h)
      have hP : P ≠ 0 := fun h' => h (by simp [h'])
      have hPdeg : P.degree = ((k + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hP, w773064]
      exact w693402 P Q hP hcop k _ (fun a => hPdeg ▸ w327331 a) hsum
    · have w398051 : Q.natDegree = k + 1 := le_antisymm w308868 (le_natDegree_of_ne_zero h)
      have hQ : Q ≠ 0 := fun h' => h (by simp [h'])
      have w382668 : Q.degree = ((k + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hQ, w398051]
      have hsum' : ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), C (c (Fin.rev a, b)) * X ^ (b : ℕ)) *
          Q ^ (a : ℕ) * P ^ (k - a) = 0 := by
        have e := (Equiv.sum_comp Fin.revPerm (fun a : Fin (k + 1) =>
          (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)) * P ^ (a : ℕ) * Q ^ (k - a))).trans hsum
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) e
        have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.mp a.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev]
        rw [show k + 1 - ((a : ℕ) + 1) = k - a by omega, show k - (k - (a : ℕ)) = a by omega]
        ring
      intro a
      have := w693402 Q P hQ hcop.symm k _ (fun a => w382668 ▸ w327331 _) hsum' (Fin.rev a)
      simpa using this
  intro w085426
  obtain ⟨a, b⟩ := w085426
  have h1 := congrArg (fun p => p.coeff (b : ℕ)) (hB0 a)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Fin.val_inj] at h1
  simpa using h1

theorem w985314 (P Q : L[X]) (n : ℕ) (w513159 : P.natDegree ≤ n) (w308868 : Q.natDegree ≤ n)
    (w085426 : Fin n × Fin n) : w002935 P Q n w085426 ∈ degreeLT L (n ^ 2) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := w085426
  rw [mem_degreeLT]
  refine degree_le_natDegree.trans_lt ?_
  have h1 : (w002935 P Q n (⟨a, ha⟩, ⟨b, hb⟩)).natDegree ≤ a * n + (n - 1 - a) * n + b := by
    unfold w002935
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add ?_ ?_)) ?_)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ w513159)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ w308868)
    · exact natDegree_X_pow_le _
  have h2 : a * n + (n - 1 - a) * n + b < n ^ 2 := by
    have e : a * n + (n - 1 - a) * n = (n - 1) * n := by rw [← add_mul]; congr 1; omega
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  exact_mod_cast h1.trans_lt h2

theorem v137598 (A B : L) (N a : ℕ) (ha : a ≤ N) :
    ∏ j : Fin N, (if (j : ℕ) < a then A else B) = A ^ a * B ^ (N - a) := by
  refine (Fin.prod_univ_eq_prod_range (fun j => if j < a then A else B) N).trans ?_
  have h1 : (Finset.range N).filter (fun j => j < a) = Finset.range a := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range N).filter (fun j => ¬ j < a) = Finset.Ico a N := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2, Finset.card_range, Nat.card_Ico]

end Indep

section w075803
variable {L : Type} [Field L] [NumberField L]

theorem w710615 (P Q : L[X]) (n : ℕ) (x : L) (hV : (![P.eval x, Q.eval x] : Fin 2 → L) ≠ 0) :
    logHeight (fun w085426 : Fin n × Fin n => (w002935 P Q n w085426).eval x) ≤
      ((n - 1 : ℕ) : ℝ) * (logHeight ![P.eval x, Q.eval x] + logHeight ![x, 1]) := by
  have hY : (![x, 1] : Fin 2 → L) ≠ 0 := fun h => by simpa using congrFun h 1
  let xs : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 → L :=
    Sum.elim (fun _ => ![P.eval x, Q.eval x]) (fun _ => ![x, 1])
  have hxs : ∀ a, xs a ≠ 0 := by
    rintro (a | a)
    · exact hV
    · exact hY
  have w434411 := logHeight_fun_prod_eq (ι := fun _ => Fin 2) hxs
  let w996693 : Fin n × Fin n → (Fin (n - 1) ⊕ Fin (n - 1) → Fin 2) := fun w085426 =>
    Sum.elim (fun j => if (j : ℕ) < w085426.1 then 0 else 1) (fun j => if (j : ℕ) < w085426.2 then 0 else 1)
  have hcomp : (fun w085426 : Fin n × Fin n => (w002935 P Q n w085426).eval x) =
      (fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) ∘ w996693 := by
    funext w085426
    have ha : (w085426.1 : ℕ) ≤ n - 1 := by have := w085426.1.isLt; omega
    have hb : (w085426.2 : ℕ) ≤ n - 1 := by have := w085426.2.isLt; omega
    have e1 : ∏ j : Fin (n - 1), (![P.eval x, Q.eval x] : Fin 2 → L) (if (j : ℕ) < w085426.1 then 0 else 1) =
        P.eval x ^ (w085426.1 : ℕ) * Q.eval x ^ (n - 1 - w085426.1) := by
      rw [← v137598 _ _ _ _ ha]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have e2 : ∏ j : Fin (n - 1), (![x, 1] : Fin 2 → L) (if (j : ℕ) < w085426.2 then 0 else 1) =
        x ^ (w085426.2 : ℕ) := by
      have := v137598 x 1 (n - 1) _ hb
      rw [one_pow, mul_one] at this
      rw [← this]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp only [Function.comp, Fintype.prod_sum_type, xs, w996693, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2]
    simp [w002935, eval_mul, eval_pow, eval_X]
  calc _ = logHeight ((fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) ∘ w996693) := by
        rw [hcomp]
    _ ≤ logHeight (fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (xs a) := w434411
    _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [xs]
        ring

end w075803

theorem w112995 (m0 : v568754.v132643) : v568754.w323815 := by
  intro L _ _ n g U A hn hA
  obtain ⟨w513159, w308868, hcop, htop, -, -, w700420, w713276, -⟩ := m0 L n g
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun i => w002935 (v568754.w255389 g.F) (v568754.w255389 g.G) n (e i), ?_, ?_⟩
  · have hli : LinearIndependent L (fun i => w002935 (v568754.w255389 g.F) (v568754.w255389 g.G) n (e i)) :=
      (w700237 _ _ n hn hcop w513159 w308868 htop).comp e e.injective
    have hle : Submodule.span L (Set.range fun i => w002935 (v568754.w255389 g.F) (v568754.w255389 g.G) n (e i)) ≤
        degreeLT L (n ^ 2) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact w985314 _ _ n w513159 w308868 (e i)
    have : FiniteDimensional L (degreeLT L (n ^ 2)) :=
      LinearEquiv.finiteDimensional (degreeLTEquiv L (n ^ 2)).symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, Fintype.card_fin, (degreeLTEquiv L (n ^ 2)).finrank_eq,
      Module.finrank_fin_fun]
  · intro x hx
    have hv1 : (![x, 1] : Fin 2 → L) ≠ 0 := fun h => by simpa using congrFun h 1
    have hV : (![(v568754.w255389 g.F).eval x, (v568754.w255389 g.G).eval x] : Fin 2 → L) ≠ 0 := by
      rw [← w700420 x]; exact w713276 _ hv1
    have h1 := w710615 (v568754.w255389 g.F) (v568754.w255389 g.G) n x hV
    have h2 : logHeight (fun i => (w002935 (v568754.w255389 g.F) (v568754.w255389 g.G) n (e i)).eval x) ≤
        logHeight (fun w085426 => (w002935 (v568754.w255389 g.F) (v568754.w255389 g.G) n w085426).eval x) :=
      logHeight_comp_le (⇑e) (fun w085426 => (w002935 (v568754.w255389 g.F) (v568754.w255389 g.G) n w085426).eval x)
    have h3 := hA x hx
    rw [w700420 x, logHeight₁_eq_logHeight] at h3
    have hS0 : 0 ≤ logHeight (![(v568754.w255389 g.F).eval x, (v568754.w255389 g.G).eval x] : Fin 2 → L) +
        logHeight (![x, 1] : Fin 2 → L) := add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hc] at h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]

end w018216.M
