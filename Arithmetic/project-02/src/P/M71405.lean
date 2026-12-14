import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

private theorem w975530 {K : Type} [Field K] [Algebra w687479 K] {β : Valuation w687479 ℝ≥0} {μ : Valuation K ℝ≥0}
    (h : ∀ a, μ (algebraMap w687479 K a) = β a) {A : Set K} {y : ℝ≥0} (hy : y ≠ 0) (z : K) (hA : ∀ a ∈ A, μ (z * a) < y)
    {φ : K} (hφ : φ ∈ v248192 (v115716 β) A) : μ (z * φ) < y := by
  obtain ⟨n, c, q, h1, rfl⟩ := hφ
  rw [Finset.mul_sum]
  refine μ.map_sum_lt hy fun i _ => ?_
  rw [mul_smul_comm, Algebra.smul_def, map_mul, h]
  exact (mul_le_of_le_one_left' (mod_cast (h1 i).2)).trans_lt (hA _ (h1 i).1)

theorem w795097 : w183353 := by
  rintro T hF K _ _ _ X s b hb β g ν n₀ _ G q hn ⟨m, rfl⟩ hq hG η ⟨h1, h2⟩
  have cs : ∀ {c ρ μ}, 0 < ρ → v930162 β X.x c ρ μ → ∀ a, μ (algebraMap w687479 K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly w687479 β c ρ hρ).const] at this
    exact_mod_cast this
  have w247127 : 2 * n₀ + (2 * m + 1) - 1 = 2 * (n₀ + m) := by omega
  have w187560 : 2 * n₀ + (2 * m + 1) - 1 ∈ v673867 n₀ (2 * m + 1) := by
    simp only [v673867, Finset.mem_insert, true_or, or_true]
  have r2 : η ∈ X.R 2 0 := by
    obtain ⟨n, c, e, h, rfl⟩ := h1
    exact (hG.w305471 2 (by simp [v673867])).1.le (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h i).1))
  have lo : ∀ c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → μ η * ρ ^ 2 ≤ 1 := fun c ρ hρ μ hμ => by
    lift ρ to ℝ≥0 using hρ.le
    have p : 0 < ρ ^ 2 := pow_pos hρ 2
    have : μ η ≤ 1 / ρ ^ 2 := le_of_forall_gt fun y hy => one_mul η ▸ w975530 (cs hρ hμ) (zero_le.trans_lt hy).ne' 1 (by
      rintro _ ⟨j, rfl⟩
      rw [one_mul]
      exact lt_of_le_of_lt ((le_div_iff₀ p).mpr (mod_cast hG.low 2 (by simp [v673867]) j c ρ hρ μ hμ)) hy) h1
    exact_mod_cast (le_div_iff₀ p).mp this
  have w080042 : η ^ (n₀ + m) ∈ X.R (2 * n₀ + (2 * m + 1) - 1 : ℕ) 0 := w247127 ▸ (hF K X).2.1 2 _ η r2
  obtain ⟨n1, w570428⟩ := hG.w305471 _ w187560
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).mp (n1.ge w080042)
  have t1 : w482155 (v115716 β) X b (2 * n₀ + (2 * m + 1) - 1) (η ^ (n₀ + m)) ≤ 1 := Real.iSup_le (fun π => by
    rcases (β (b π.1 - b π.2)).coe_nonneg.eq_or_lt with h | h
    · rw [w648733, show v115716 β (b π.1 - b π.2) = 0 from h.symm, zero_div, zero_pow (by omega), mul_zero]
      exact zero_le_one
    · obtain ⟨μ, m1, w066881⟩ := T.w141777 w687479 K X s b hb β _ _ w080042 (b π.1) _ h
      refine w066881.trans ?_
      rw [w247127, map_pow, NNReal.coe_pow, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) (lo _ _ h μ m1)) zero_le_one
  have c1 : η ^ (n₀ + m) ∈ v248192 (v115716 β) (.range (G (2 * n₀ + (2 * m + 1) - 1))) := ⟨_, a, _, fun i => ⟨⟨i, rfl⟩, by
    have := (le_ciSup (Finite.bddAbove_range fun i => v115716 β (a i)) i).trans (w570428 a).1
    rw [ha, Real.exp_zero, one_mul] at this
    exact this.trans t1⟩, ha.symm⟩
  refine ⟨r2, fun i => ?_⟩
  obtain ⟨Z, w512847⟩ := hG.thin i
  refine Z.finite_toSet.subset fun ρ ⟨hρ, h⟩ => by_contra fun hz => h.not_gt ?_
  obtain ⟨μ, m1, w066881⟩ := T.w141777 w687479 K X s b hb β 2 η r2 (b i) ρ hρ
  obtain ⟨w617143, w020316⟩ := w512847 ρ hρ hz μ m1
  have l1 := fun w hw j => hG.low w hw j _ ρ hρ μ m1
  lift ρ to ℝ≥0 using hρ.le
  have p : 0 < ρ ^ (2 * (n₀ + m + 1)) := pow_pos hρ _
  have w253539 := (one_div_pos.mpr p).ne'
  have k := w975530 (cs hρ m1) w253539 η (by
    rintro _ ⟨j, rfl⟩
    refine one_mul (η * _) ▸ w975530 (cs hρ m1) w253539 1 ?_ (h2 j)
    rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, hi, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [one_mul, lt_div_iff₀ p, Algebra.smul_def, map_mul, cs hρ m1, ← NNReal.coe_lt_coe] <;> push_cast
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (w617143 n₀ (by simp [v673867]) i i') (l1 (2 * m + 1) (by simp [v673867]) l))
    · refine lt_of_eq_of_lt ?_ (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (w020316 i hi)
        (l1 _ w187560 l))
      rw [show (ρ : ℝ) ^ (2 * n₀ + (2 * m + 1) - 1) = ρ ^ (2 * (n₀ + m)) by rw [w247127]]
      ring
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (β q).coe_nonneg hq
        (l1 (2 * n₀ + (2 * m + 1) + 1) (by simp [v673867]) i))) c1
  rw [lt_div_iff₀ p, ← pow_succ', map_pow, pow_mul, ← mul_pow, pow_lt_one_iff (by omega)] at k
  exact w066881.trans_lt (mod_cast k)

end w439130.w893729.v010040
