module

public import P.M66928
public import P.M58097

@[expose] public section

namespace w387988

open Real

private lemma w290694 : Nat.log 2 w033857 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [w033857]

private lemma w009750 : w667882 = 178560 := by
  rw [w667882, w246026, w290694]

private lemma w313061 {C : ℕ} (hC : C ≤ 200000) (h : w647721 C) : w339757 := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have w463900 : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' w463900

theorem w762633 : w339757 :=
  w313061 (by rw [w009750]; norm_num) w498855

end w387988
