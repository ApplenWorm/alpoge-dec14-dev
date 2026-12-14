module
public import P.M66073
public import P.M22364
public import P.M32891
public import P.M23531

@[expose] public section

namespace w439130.v648205.w308999
open w439130.v447140.v804606

theorem w893186 (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem w125221 {A : ℕ → ℕ → ℕ → ℕ} (hA : w518217 A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (w867565 : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := w658676 hA w397538 w358349
    n 0 hn x hsum hg w867565 i
  have hR : ((w351061.w856042 (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem w714934 {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem w635857 : w010373 := by
  intro A hA r x hr hsum w867565 hg i
  have hρ := w893186 (∏ j, x j).natAbs
  have w221389 : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have w234689 : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (w125221 hA 2 le_rfl x hsum w867565 hg i).trans
      (w714934 w221389 (Real.exp_pos _).le hρ (by decide))
  · exact (w125221 hA 3 (by norm_num) x hsum w867565 hg i).trans
      (w714934 w234689 (Real.exp_pos _).le hρ (by decide))

end w439130.v648205.w308999
