import P.M84950

section

noncomputable section
namespace w403962.w179356.v298554.w644841
open w439130 w439130.V MvPolynomial Height
open Fintype (card)

theorem w446094 {q : ℚ} {N : ℤ} {M : ℕ} (hM : 0 < M) (h : q * M = N) :
    logHeight₁ q ≤ Real.log (max N.natAbs M : ℕ) := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : (q.num : ℚ) * M = N * q.den := by rw [← Rat.mul_den_eq_num, ← h]; ring
  have h2 : q.num * (M : ℤ) = N * (q.den : ℤ) := by exact_mod_cast h1
  have hab : q.num.natAbs * M = N.natAbs * q.den := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using this
  have hden : q.den ≤ M :=
    Nat.le_of_dvd hM (q.reduced.symm.dvd_of_dvd_mul_left (by rw [hab]; exact dvd_mul_left _ _))
  have hnum : q.num.natAbs ≤ N.natAbs := by
    rcases Nat.eq_zero_or_pos N.natAbs with h0 | h0
    · rw [h0, zero_mul, Nat.mul_eq_zero] at hab
      rcases hab with hab | hab
      · rw [hab, h0]
      · omega
    · exact Nat.le_of_dvd h0 (q.reduced.dvd_of_dvd_mul_right
          (by rw [← hab]; exact dvd_mul_right _ _))
  have hpos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le q.pos (le_max_right _ _))
  exact Real.log_le_log hpos (Nat.cast_le.mpr (max_le_max hnum hden))

theorem w911929 {q : ℚ} {a c : ℕ} (h : a ≤ c) :
    q ^ a * (q.den : ℚ) ^ c = (q.num : ℚ) ^ a * (q.den : ℚ) ^ (c - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, Rat.mul_den_eq_num]

theorem w861665 {q : ℚ} {a c : ℕ} (h : a ≤ c) :
    |q.num ^ a * (q.den : ℤ) ^ (c - a)| ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) ^ c := by
  have h1 : |q.num| ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : (q.den : ℤ) ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |q.num| ^ a * (q.den : ℤ) ^ (c - a)
      ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) ^ a * ((max q.num.natAbs q.den : ℕ) : ℤ) ^ (c - a) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 a) (pow_le_pow_left₀ (by positivity) h2 _)
          (by positivity) (by positivity)
    _ = ((max q.num.natAbs q.den : ℕ) : ℤ) ^ c := by rw [← pow_add, Nat.add_sub_cancel' h]

theorem w240756 {c : ℕ} {ι : Type} [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
    (hP : w439130.V.w618655.v992012 c P) :
    logHeight₁ (aeval y P) ≤ c * Real.log 2 + c * ∑ l, logHeight₁ (y l) := by
  classical
  have w795580 : ∀ m ∈ P.support, ∀ l, m l ≤ c := fun m hm l =>
    (monomial_le_degreeOf l hm).trans ((degreeOf_le_totalDegree P l).trans hP.1)
  have w740734 : ∀ l, 0 < max (y l).num.natAbs (y l).den :=
      fun l => lt_of_lt_of_le (y l).pos (le_max_right _ _)
  have heq : aeval y P * ((∏ l, (y l).den ^ c : ℕ) : ℚ) =
      ((∑ m ∈ P.support, P.coeff m * ∏ l, (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l) : ℤ) :
          ℚ) := by
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [algebraMap_int_eq, Int.coe_castRingHom, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => w911929 (w795580 m hm l))
  have hsum : ∑ m ∈ P.support, |P.coeff m| ≤ 2 ^ c := by
    have h := (Nat.cast_le (α := ℤ)).mpr hP.2
    push_cast [← Int.abs_eq_natAbs] at h
    exact h
  have hN : |∑ m ∈ P.support, P.coeff m * ∏ l, (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)| ≤
      2 ^ c * ((∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) := by
    calc _ ≤ ∑ m ∈ P.support, |P.coeff m * ∏ l, (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ P.support, |P.coeff m| * ((∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, Finset.abs_prod, Nat.cast_prod]
          simp only [Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ =>
                w861665 (w795580 m hm l))
            (abs_nonneg _)
      _ = (∑ m ∈ P.support, |P.coeff m|) * ((∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have w681562 : (∑ m ∈ P.support, P.coeff m * ∏ l,
      (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)).natAbs ≤ 2 ^ c * ∏ l,
          max (y l).num.natAbs (y l).den ^ c := by
    have : ((∑ m ∈ P.support, P.coeff m * ∏ l,
        (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)).natAbs : ℤ) ≤
            ((2 ^ c * ∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact_mod_cast hN
    exact_mod_cast this
  have hM : ∏ l, (y l).den ^ c ≤ 2 ^ c * ∏ l, max (y l).num.natAbs (y l).den ^ c :=
    (Finset.prod_le_prod fun l _ => Nat.pow_le_pow_left (le_max_right _ _) c).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos c))
  have w931902 : 0 < ∏ l, (y l).den ^ c := Finset.prod_pos fun l _ => pow_pos (y l).pos c
  have hle := (w446094 w931902 heq).trans
    (Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le w931902 (le_max_right _ _)))
        (Nat.cast_le.mpr (max_le w681562 hM)))
  have w463900 : Real.log ((2 ^ c * ∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℝ) =
      c * Real.log 2 + c * ∑ l, logHeight₁ (y l) := by
    push_cast
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr
        fun l _ => by have := w740734 l; positivity),
      Real.log_pow, Real.log_prod (fun l _ => by have := w740734 l; positivity), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.log_pow, Rat.logHeight₁_eq_log_max]
    push_cast
    rfl
  exact hle.trans w463900.le

end w403962.w179356.v298554.w644841

namespace w403962.w179356.v298554
open w439130 w439130.V
open Fintype (card)

theorem w999789 : w644841 := by
  intro c ι _ y P h hP hy
  refine (w644841.w240756 y P hP).trans ?_
  have hsum : ∑ l, Height.logHeight₁ (y l) ≤ card ι * h := by
    simpa [Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ h
        fun l _ => hy l
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hsum hc, mul_le_mul_of_nonneg_left h2 hc]

end w403962.w179356.v298554
