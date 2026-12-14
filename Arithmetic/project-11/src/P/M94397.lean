import P.M46214

open MvPolynomial

namespace w403962.w233010.w854193
open w439130

private lemma w396755 {x : ℤ} (hx : |x| ≤ 3) : w439130.v023688 x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold w439130.v023688
  linarith

private lemma w976522 {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : v665907 k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (w396755 (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma w157955 {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma w866383 (r : ℕ) (v : Fin 3)
    (a : w937576 r →₀ ℕ) : |(v489398 r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (w157955 _ a).trans (by norm_num)
  · exact (w157955 _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (w937576 r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (w937576 r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (w937576 r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (w937576 r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [w157955 (Sum.inl 0 : w937576 r) a,
                                       w157955 (Sum.inl 1 : w937576 r) a])

private lemma w125765 (r : ℕ) (v : Fin 3) : (v489398 r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [v489398, totalDegree_X]
  · simp [v489398, totalDegree_X]
  · simp only [v489398, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma w090675 (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (w937576 r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (w937576 r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma w358345 (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (w937576 r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (w937576 r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem w814634 : w881079 := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have w578897 : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => w976522 hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((w125765 r v).trans w578897) ?_)
    exact (w358345 r v).trans hk
  · obtain ⟨s, hs⟩ := w090675 r v
    classical
    rw [v748800, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := w866383 r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact w976522 hQ' (by simpa [v485645, totalDegree_X] using w578897)
        fun a => (w157955 _ a).trans (by norm_num)
    · exact w976522 hQ' (by simp [v485645]) fun a => by
        classical
        simp only [v485645, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact w976522 hQ' (by simp [v485645]) fun a => by
        classical
        simp only [v485645, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact w976522 hQ' ((w125765 r _).trans w578897)
        fun a => (w866383 r _ a).trans (by norm_num)

end w403962.w233010.w854193
