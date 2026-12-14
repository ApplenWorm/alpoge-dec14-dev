module
public import P.M80389
public import P.M48449

@[expose] public section

namespace w387988

open Real Polynomial w351061 NumberField

private lemma w799737 {m : ℕ} (hm : 0 < m) : w856042 m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma w197080 {b F : ℤ} (h : b * F ≠ 0) :
    (w856042 (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : w856042 (b * F).natAbs ≤ (b * F).natAbs := w799737 (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def w337949 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ w810378 : ℕ, 2 ≤ w810378 → (∀ i, |f.coeff i| ≤ (w810378 : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      w808530 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (w810378 : ℝ) ^ A n j * |(w808530 f a b : ℝ)|

def w257332 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem w926829 {M : ℕ → ℕ → ℕ} (h : w086084 M) :
    w337949 (w257332 M) := by
  intro n j f hsep w795580 w810378 w244673 w639332 a b hab hF
  subst w795580
  have w735236 : (2 : ℝ) ≤ w810378 := by exact_mod_cast w244673
  have w521426 : (1 : ℝ) ≤ (w810378 : ℝ) ^ w257332 M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have w785883 : 1 ≤ |(w808530 f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |w808530 f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have w350689 : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [w350689, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le w521426 w785883
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * w808530 f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep w810378 j w244673 w639332 a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have w657158 : |(b : ℝ)| ≤ H := le_max_right _ _
    have w152520 : 0 < H := by linarith
    have w062432 := w197080 hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (w810378 : ℝ) ^ w257332 M f.natDegree j * |(w808530 f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (w810378 : ℝ) ^ M f.natDegree j * (w856042 (b * w808530 f a b).natAbs : ℝ) := h1
        _ ≤ (w810378 : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(w808530 f a b : ℝ)|) := by
          gcongr
        _ ≤ (w810378 : ℝ) ^ M f.natDegree j * (H * |(w808530 f a b : ℝ)|) := by
          gcongr
        _ = (w810378 : ℝ) ^ w257332 M f.natDegree j * |(w808530 f a b : ℝ)| * H := by
          rw [w257332]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add w152520, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 w152520

theorem w733916 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (w257332 M) := by
  exact hM

theorem w857128 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    w257332 M n j ≤ w257332 M' n j := by
  exact hMM' n j

theorem w238985 {A : ℕ → ℕ → ℕ} (h : w337949 A) :
    w201697 := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep w795580 w810378 w244673 w639332 a b hab hF
  set N : ℕ := ⌈w810378⌉₊ with hN
  have w191912 : w810378 ≤ N := Nat.le_ceil w810378
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans w244673 w191912
    exact_mod_cast this
  have w815301 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (w639332 i) w191912
    exact_mod_cast this
  have h1 := h n j f hsep w795580 N hN2 w815301 a b hab hF
  have w119855 : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have w350689 : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [w350689]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have w354342 : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have w729679 : (N : ℝ) ≤ w810378 ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < w810378 + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have w646132 : (N : ℝ) ^ A n j ≤ w810378 ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w729679 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le w119855 w354342
    _ ≤ (N : ℝ) ^ A n j * |(w808530 f a b : ℝ)| := h1
    _ ≤ w810378 ^ (2 * (A n j : ℝ)) * |(w808530 f a b : ℝ)| := by
      gcongr

end w387988
