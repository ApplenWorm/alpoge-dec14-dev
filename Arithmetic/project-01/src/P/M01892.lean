import P.M99403
import P.M14224
set_option autoImplicit false

namespace w341306.w618655.w384949
open w341306.w074002 Module
variable {L : Type} [Field L] {A : ℝ}
theorem int (z : ℤ) (a : 1 ≤ A) (h : (z.natAbs : ℝ) ≤ A) : v074912 A (z : L) := by
  refine ⟨⟨1, one_pos, by rwa [Nat.cast_one], (v284890 1).mul (isIntegral_algebraMap (R := ℤ) (A := L) (x := z))⟩, fun ι => ?_⟩
  rwa [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
theorem w095070 (a : 1 ≤ A) : v074912 A (0 : L) := by
  have h := int (L := L) 0 a (by simpa using zero_le_one.trans a)
  rwa [Int.cast_zero] at h
theorem w884068 (a : 1 ≤ A) : v074912 A (1 : L) := by
  have h := int (L := L) 1 a (by simpa using a)
  rwa [Int.cast_one] at h
theorem w942729 {κ : Type} (x : κ → L) (h : ∀ i, v074912 A (x i)) (s : Finset κ) : v074912 ((A * 2) ^ s.card) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact w095070 (pow_zero _).ge
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ, ← mul_assoc, add_comm (x a)]
    exact add ih (h a)
theorem v780494 {κ : Type} (x : κ → L) (h : ∀ i, v074912 A (x i)) (s : Finset κ) : v074912 (A ^ s.card) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact w884068 (pow_zero _).ge
  | cons a s m ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact mul (h a) ih
theorem w161593 {p b σ : ℕ} (hb : b ≤ σ) (hp : p ≤ σ) (A2 : 2 ≤ A) {y : Fin p → L} (h : ∀ i, v074912 A (y i)) {t : L} (v : Val b y t) : v074912 (A ^ ((σ + (σ + 1)) * (σ + 1) ^ σ)) t := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := v
  have A1 : 1 ≤ A := one_le_two.trans A2
  have q : ∀ w : Fin b → Option (Fin p), v074912 (A ^ b * A ^ b) (MvPolynomial.aeval y (MvPolynomial.C (a w) * ∏ j, (w j).elim 1 MvPolynomial.X : MvPolynomial (Fin p) ℤ)) := fun w => by
    rw [map_mul, map_prod, MvPolynomial.aeval_C, eq_intCast]
    have l : ((a w).natAbs : ℝ) ≤ 2 ^ b := by exact_mod_cast (ha w).trans b.lt_two_pow_self.le
    refine mul (int _ (one_le_pow₀ A1) (l.trans (pow_le_pow_left₀ zero_le_two A2 b))) (mono (v780494 (A := A) _ (fun j => ?_) _) (by rw [Finset.card_univ, Fintype.card_fin]))
    cases w j with
    | none => simpa using w884068 A1
    | some i => simpa using h i
  rw [v116123, map_sum]
  refine mono (w942729 _ q _) ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left A2 (by positivity)) _).trans ?_
  rw [← pow_add, ← pow_succ, ← pow_mul]
  exact pow_le_pow_right₀ A1 (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.succ_le_succ hp) b).trans (Nat.pow_le_pow_right σ.succ_pos hb)))
end w341306.w618655.w384949
namespace w341306.w618655.w384949
theorem w455305 {L : Type} [Field L] {b : ℕ} (a : Fin b → L) (a0 : a ≠ 0) : ∃ f : Polynomial L, f ≠ 0 ∧ f.natDegree ≤ b ∧ (∀ i, f.coeff i = 0 ∨ ∃ k, f.coeff i = a k) ∧
    ∀ t, f.eval t = ∑ k, a k * t ^ (k : ℕ) := by
  have c : ∀ k : Fin b, (∑ k : Fin b, Polynomial.monomial k (a k)).coeff k = a k := fun k => by
    simp [Polynomial.coeff_monomial, Fin.val_inj]
  refine ⟨∑ k : Fin b, Polynomial.monomial k (a k), fun z => a0 (funext fun k => by rw [← c, z]; rfl),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => (Polynomial.natDegree_monomial_le _).trans k.2.le, fun i => ?_, fun t => by simp [Polynomial.eval_finsetSum]⟩
  by_cases h : i < b
  · exact .inr ⟨⟨i, h⟩, c ⟨i, h⟩⟩
  · have n : ∀ k : Fin b, (k : ℕ) ≠ i := fun k q => h (q ▸ k.2)
    exact .inl (by simp [Polynomial.coeff_monomial, n])
theorem v952775 (s σ r : ℕ) (w575353 : 0 < r) : s * (σ + 1 + (2 * r + 1) + 1) ≤ (2 * r) ^ (s + (σ + 5)) := by
  have u : 1 < 2 * r := by omega
  have a := (Nat.lt_pow_self (n := σ + 4) u).le
  rw [pow_add, pow_succ]
  exact Nat.mul_le_mul (Nat.lt_pow_self u).le (le_trans (by nlinarith) (Nat.mul_le_mul_right _ a))
end w341306.w618655.w384949
open w341306.w074002 w341306.w618655.w384949 in
theorem w341306.w618655.w151313 : w341306.w618655.w087046 → w341306.w618655.w899759 → w341306.w618655.w903617 → w341306.w618655.w459989 := by
  intro w537204 _ _
  refine ⟨fun σ => (σ + (σ + 1)) * (σ + 1) ^ σ + (σ + 5), ((w537204 _ _).1 ((w537204 _ _).1 ((w537204 _ _).1 Primrec.id Primrec.succ).1 ((w537204 _ _).1 Primrec.succ Primrec.id).2.2.1).2.1
    ((w537204 _ _).1 Primrec.id (Primrec.const 5)).1).1.to_comp, fun σ b hb p hp L _ _ a y H H1 ha al => ?_⟩
  obtain ⟨c, c0, hc, e⟩ := al
  obtain ⟨f, w085608, dg, co, ev⟩ := w455305 c c0
  have G2 : 2 ≤ 2 * H := by linarith
  have w979360 : 1 ≤ 2 * H := by linarith
  refine mono (v485831 (A := (2 * H) ^ ((σ + (σ + 1)) * (σ + 1) ^ σ)) (m := σ) le_rfl (G2.trans (le_self_pow₀ w979360 (by positivity))) w085608 (dg.trans hb) (fun i _ => ?_) ((ev y).trans e)) ?_
  · rcases co i with q | ⟨k, q⟩
    · rw [q]
      exact w095070 (one_le_pow₀ w979360)
    · rw [q]
      exact w161593 hb hp G2 (fun j => mono (ha j) (by linarith)) (hc k)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ w979360 (v952775 _ σ _ Module.finrank_pos)
