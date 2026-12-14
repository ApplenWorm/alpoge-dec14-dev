import P.M73138
import P.M80280

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w321247
open MvPolynomial w399838.K w060607 w581521 w581521.Z w581521.H
open w810138.F (w340002 w071643)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem w518208 (f1 : w810138.F.w047994) (w418513 : w092298) (w133967 : w627434) : w441755 := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ w340002 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : w671894 (A 12 R) fun y => y ∈ w249891 η := w474077 (w307156 (w367014 o (w214441 11 R)) (n.trans (w214441 11 R)) (w133967 s κ η I R o n pre)) (w160126 11 R).ge
  have l := w214441 1 R
  have l' := w214441 21 R
  choose Q w087246 w105579 w358612 using fun t => (h t).2.elim fun Q => w418513 s κ η I (A 1 R) (w367014 o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (w069397 (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (w541192 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, w541192]; exact w599283 (by omega) R
  replace v := w474077 v (w599283 (show 12 ≤ 21 by omega) R)
  rw [e] at w105579 w358612
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [w358612 t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ w249891 η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (w071643 w340002 η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, w348348 (fun y => y ∈ w249891 η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (w087246 t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (w087246 t).1 (w105579 t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, w223984, y2⟩, H⟩ := v537254 (w367014 o l') (n.trans l') (hτ.trans l') v (fun t => w456392 (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', w456392 p1 k, w456392 p2 k, fun m => y2 (by have := w223984 _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (w008539 (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((w214441 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact w456392 (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact w907492 (Int.cast_one (R := ℂ) ▸ w511838 (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ w907492 (w031921 w)

end w399838.Z.w321247
