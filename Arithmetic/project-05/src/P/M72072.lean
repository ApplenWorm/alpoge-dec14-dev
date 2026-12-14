module
public import P.M35658
public import P.M43556

@[expose] public section

namespace w387988

open Real Polynomial w351061 NumberField

def w750167 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ w810378 : ℕ, 2 ≤ w810378 → (∀ i, |f.coeff i| ≤ (w810378 : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → w009707 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (w810378 : ℝ) ^ A n j * |((w009707 n f a b : ℤ) : ℝ)|

def w565962 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  w257332 M n j + M (n - 1) j

private lemma w569954 {F : ℤ} (h : F ≠ 0) : (w856042 F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : w856042 F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma w233371 (f : ℤ[X]) (a b : ℤ) :
    w009707 f.natDegree f a b = w808530 f a b := rfl

private lemma w478901 (f : ℤ[X]) (a b : ℤ) :
    w009707 (f.natDegree + 1) f a b = b * w808530 f a b := by
  rw [w009707, w808530, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem w779926 {M : ℕ → ℕ → ℕ} (h : w086084 M) :
    w750167 (w565962 M) := by
  intro n j f hsep h1 h2 w810378 w244673 w639332 a b hab hF
  have w521426 : (1 : ℝ) ≤ w810378 := by exact_mod_cast (by omega : 1 ≤ w810378)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [w233371] at hF ⊢
    have hT := w926829 h f.natDegree j f hsep rfl w810378 w244673 w639332
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ w521426 (Nat.le_add_right _ _)
  · subst hn
    rw [w478901] at hF ⊢
    have hR := h f hsep w810378 j w244673 w639332 a b hab hF
    have w354342 : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [w354342] at hR
    refine hR.trans (mul_le_mul ?_ (w569954 hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ w521426 ?_
    simp only [w565962, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem w774083 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (w565962 M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem w135345 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : w565962 M n j ≤ w565962 M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem w919063 {A : ℕ → ℕ → ℕ}
    (h : w750167 A) : w601914 := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 w810378 w244673 w639332 a b hab hF
  set H := ⌈w810378⌉₊ with hH
  have w383431 : w810378 ≤ H := Nat.le_ceil w810378
  have w775326 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have w654324 : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (w639332 i).trans w383431
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H w775326 w654324 a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have w862095 : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ w810378 ^ (2 * (A n j : ℝ)) := by
    have w119855 : (H : ℝ) ≤ w810378 ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ w810378)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w119855 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((w009707 n f a b : ℤ) : ℝ)| := hW
    _ ≤ w810378 ^ (2 * (A n j : ℝ)) * |((w009707 n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end w387988
