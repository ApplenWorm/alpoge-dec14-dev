module

public import P.M01098

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584
open MvPolynomial w439130.V.w618655 w387988.w233111 w439130.w979832.v249888

namespace w131430


def w909110 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def w273949 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def w914229 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def v015178 (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem w826224 (c : Fin 3) (t : Fin 2) : w262911 c (w406231 c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem w189029 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : w703729 c x x₀ (w262911 c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [w703729, w262911, w406231]

theorem w183885 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : w703729 c x x₀ (w909110 i) = x i + 1 := by
  fin_cases i <;> simp [w703729, w909110]

theorem w607950 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : w703729 c x x₀ (w273949 i) = x i - x₀ i := by
  fin_cases i <;> simp [w703729, w273949]

theorem w415311 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    w703729 c x x₀ (w914229 i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [w703729, w914229]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem w159071 (h : w768047 (w951426 c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (w909110 i) = v s (w262911 c i) ∧ v s (w273949 i) = v s (w262911 c i) ∧
      v s (w914229 i) = v s (w262911 c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have w694113 := h.2.2.2 s 3
  have w033666 := h.2.2.2 s 4; have w574061 := h.2.2.2 s 5; have w727708 := h.2.2.2 s 6
  have w586233 := h.2.2.2 s 7; have w734877 := h.2.2.2 s 8; have w089285 := h.2.2.2 s 9
  simp [w951426, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 w694113 w033666 w574061 w727708 w586233 w734877 w089285
  fin_cases i <;> simp [w909110, w273949, w914229] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem w028383 (h : w768047 (w951426 c) z X v) (s : Fin 2) :
    ∑ i, X (w262911 c i) * v s (w262911 c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [w951426, w262911, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem w204931 (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (w559697 : ∀ s t, d s (w406231 c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    v015178 d (w406231 k 0) (w406231 k 1) * y c = y k ∨ v015178 d (w406231 k 0) (w406231 k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have w164424 := w559697 0 0
  have w506225 := w559697 0 1
  have w287759 := w559697 1 0
  have w554925 := w559697 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [w406231] at w164424 w506225 w287759 w554925 ⊢ <;>
    simp only [v015178, w164424, w506225, w287759, w554925] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem w869717 (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    w015344 X v ![p, q] = v015178 d i j / (X p * X q) := by
  simp [w015344, Matrix.det_fin_two, hp, hq, v015178]
  ring



theorem w640816 {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem w199204 {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (w640816 hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have w463900 : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← w463900, Nat.cast_natAbs, Int.cast_abs]

theorem w500007 (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : w248526 x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [w248526, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have w644628 : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have w463900 := Real.log_le_log (by exact_mod_cast hm) w644628
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at w463900
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at w463900
  linarith


theorem w848798 {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (w337904 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (w273949 i) = d s i ∧ v s (w914229 i) = d s i) {i j : Fin 3}
    (hD : v015178 d i j = 1 ∨ v015178 d i j = -1) :
    ∃ I, w015344 (fun l => (w703729 c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((w015344 (fun l => (w703729 c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (w703729 c x x₀ p : ℚ) ≠ 0 ∧
      |((w703729 c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨w914229 i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [w415311, h]; norm_num
      · rw [w415311, h]; norm_num; exact hρ
    · refine ⟨w273949 i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [w607950]; exact_mod_cast h
      · rw [w607950, Rat.cast_intCast]; exact w337904 i
  obtain ⟨p, hp, hp0, w380396⟩ := entry i
  obtain ⟨p', hp', w595742, w533193⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [w869717 _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 w595742)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [w869717 _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((v015178 d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((w703729 c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((w703729 c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast w595742)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((w703729 c x x₀ p : ℚ) : ℝ)| * |((w703729 c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul w380396 w533193 hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem w569524 {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (w262911 c i) = d s i ∧ v s (w909110 i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : v015178 d i j * x c = x k ∨ v015178 d i j * x c = -x k) :
    ∃ J, w015344 (fun l => (w703729 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (w703729 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (w015344 (fun l => (w703729 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (w703729 c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨w909110 i, fun s => (hcols s i).2, ?_⟩
      rw [w183885, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨w262911 c i, fun s => (hcols s i).1, by rw [w189029, padicNorm.int_eq_one_iff]; exact h⟩
  have w713276 : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have w578897 : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have w346771 : padicNorm q (v015178 d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact w578897
    · rw [padicNorm.neg]; exact w578897
  have hm0 : v015178 d i j ≠ 0 := fun h0 => by simp [h0] at w346771
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', w630198⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [w869717 _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (w713276 _ hp1) (w713276 _ w630198))
  · intro s
    fin_cases s
    · exact hp1
    · exact w630198
  · rw [w869717 _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, w630198, mul_one, div_one]
    exact w346771

theorem w099776 (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end w131430

open w131430 in
theorem w417139 : w131430 := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax w337904 v w573381
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (w262911 c i) with hd
  have w559697 : ∀ s t, d s (w406231 c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, w826224]
    exact w573381.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, w189029] using w028383 w573381 s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [w248526, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (w262911 c i) = d s i ∧ v s (w909110 i) = d s i ∧ v s (w273949 i) = d s i ∧
      v s (w914229 i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := w159071 w573381 s i
    exact ⟨rfl, h1, h2, h3⟩
  have w058356 := w204931 c (fun i => (x i : ℚ)) d w559697 hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : v015178 d (w406231 c 0) (w406231 c 1) = 1 ∨ v015178 d (w406231 c 0) (w406231 c 1) = -1 := by
    rcases w058356 with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := w848798 hρ w337904 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, w015344 (fun l => (w703729 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (w703729 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (w015344 (fun l => (w703729 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra w264725
      push Not at w264725
      have h1 : (q : ℤ) ∣ w013086 x := Finset.dvd_gcd fun k _ => w264725 k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := w204931 c (fun i => (x i : ℚ)) d w559697 hsum k
    exact w569524 q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b w055743 w261022 w946189 using hprime
  refine ⟨I, b, hI0, w055743, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (w703729 c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (w261022 q s)
  have w220495 : ∀ q : Nat.Primes, Real.log ((padicNorm q (w015344 (fun l => (w703729 c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => w099776 q hc' (w946189 q)
  simp only [w410184, hnot, and_false, ite_false, sub_zero, w220495]
  rw [w199204 hc]
  have := w500007 x c m hm hnorm hmax hc
  linarith

end w439130.w979832.w993584
