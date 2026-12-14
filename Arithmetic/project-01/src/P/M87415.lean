import Mathlib
set_option autoImplicit false

namespace w803620.w923852
open Submodule Set Filter Module MvPolynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w635399 (U : Submodule F K) (d : ℕ) (h : U.FG) (hd : Algebra.trdeg F K ≤ d) : ∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d := by
  obtain ⟨n, u, rfl⟩ := fg_iff_exists_fin_generating_family.1 h
  let R := Algebra.adjoin F (range u)
  have : Algebra.FiniteType F R := (Subalgebra.fg_iff_finiteType R).1 (Subalgebra.fg_def.2 ⟨_, finite_range u, rfl⟩)
  obtain ⟨s, g, gi, w341874⟩ := exists_finite_inj_algHom_of_fg F R
  let t := fun i => (g (X i) : K)
  have e : ∀ p, (g p : K) = aeval t p := fun p => DFunLike.congr_fun (aeval_unique (R.val.comp g)) p
  have sd : s ≤ d := by
    have : AlgebraicIndependent F t := fun p p' w => gi (Subtype.ext ((e p).trans (w.trans (e p').symm)))
    simpa using this.cardinalMk_le_trdeg.trans hd
  obtain ⟨r, m, hm⟩ : ∃ (r : ℕ) (m : Fin r → R), ∀ x : R, ∃ p : Fin r → MvPolynomial (Fin s) F, ∑ l, g (p l) * m l = x := by
    let _ := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) F) R := w341874
    obtain ⟨r, m, hm⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) F) (M := R)
    exact ⟨r, m, fun x => (mem_span_range_iff_exists_fun _).1 (hm.ge trivial)⟩
  choose p hp using hm
  let y : Option (Fin r × Fin n) → R := fun o => o.elim 1 fun q => m q.1 * ⟨u q.2, Algebra.subset_adjoin ⟨_, rfl⟩⟩
  obtain ⟨D, hD⟩ := Finite.exists_le fun q : _ × _ => (p (y q.1) q.2).totalDegree
  let W := fun n => span F {x | ∃ (α : Fin s → ℕ) (l : Fin r), (∀ i, α i ≤ n) ∧ x = (∏ i, t i ^ α i) * m l}
  have w : ∀ n (α : Fin s → ℕ) o, (∀ i, α i ≤ n) → (∏ i, t i ^ α i) * (y o : K) ∈ W (n + D) := fun n α o a => by
    rw [← hp (y o), AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    rw [MulMemClass.coe_mul, e, aeval_def, eval₂_eq', Finset.sum_mul, Finset.mul_sum]
    refine sum_mem fun β b => ?_
    rw [← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
    exact smul_mem _ _ (subset_span ⟨fun i => α i + β i, l, fun i => add_le_add (a i) ((monomial_le_degreeOf i b).trans ((degreeOf_le_totalDegree _ i).trans (hD (o, l)))),
      by simp only [pow_add, Finset.prod_mul_distrib, mul_assoc]⟩)
  have le : ∀ j, span F (range u) ^ j ≤ W (j * D + D) := fun j => by
    induction j with
    | zero => simpa [y, Submodule.one_le] using w 0 0 none fun _ => le_rfl
    | succ j ih =>
      rw [pow_succ, add_one_mul]
      refine (mul_le_mul_left ih _).trans ((span_mul_span _ _ _).trans_le (span_le.2 ?_))
      rintro _ ⟨_, ⟨α, l, a, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      simpa [y, mul_assoc] using w _ α (some (l, i)) a
  refine ⟨r * (D + 1) ^ s, fun j => ?_⟩
  let b := fun q : Fin r × (Fin s → Fin (j * D + D + 1)) => (∏ i, t i ^ (q.2 i : ℕ)) * m q.1
  have := FiniteDimensional.span_of_finite F (finite_range b)
  refine ((Submodule.finrank_mono ((le j).trans (span_mono (t := range b) ?_))).trans (finrank_range_le_card b)).trans ?_
  · rintro _ ⟨α, l, a, rfl⟩
    exact ⟨(l, fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩), rfl⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (m := (D + 1) * (j + 1)) (by nlinarith) s).trans ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right j.succ_pos sd))))

theorem w831494 {f : ℕ → ℕ} {C d : ℕ} (h : ∀ j, f j ≤ C * (j + 1) ^ d) : ∃ᶠ j in atTop, f (3 * j) ≤ 2 * 3 ^ d * f j := by
  intro n
  obtain ⟨a, n⟩ := eventually_atTop.1 n
  have g : ∀ k, (2 * 3 ^ d) ^ k ≤ f (3 ^ k * (3 * a)) := fun k => by
    induction k with
    | zero => simpa using Nat.one_le_of_lt (not_le.1 (n a le_rfl))
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_assoc 3]
      exact (Nat.mul_le_mul_left _ ih).trans (not_le.1 (n _ (by nlinarith [Nat.one_le_pow k 3 three_pos]))).le
  obtain ⟨k, e⟩ : ∃ k, k = C * (3 * a + 1) ^ d := ⟨_, rfl⟩
  have := (g k).trans ((h _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (m := (3 * a + 1) * 3 ^ k) (by nlinarith [Nat.one_le_pow k 3 three_pos]) d)))
  rw [mul_pow, mul_pow, ← mul_assoc, ← e, ← pow_mul, ← pow_mul, mul_comm d] at this
  exact (Nat.le_of_mul_le_mul_right this (by positivity)).not_gt Nat.lt_two_pow_self

end w803620.w923852
