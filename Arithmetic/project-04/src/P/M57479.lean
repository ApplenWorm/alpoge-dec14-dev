module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma w970875 (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, v405730 v W ≤ 1) :
    w824604 W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold w824604
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v w573381 ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra w651042
    have h2 : v405730 v W ≠ 2 := by have := hS v w651042; omega
    simp [Function.mem_support, h2] at w573381

private lemma w059030 {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma w926096 (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast w059030 hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma w558809 {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := w059030 h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem w321680 : w483412 := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, w081924, hp, w692786, w619423⟩
  subst hj
  have h := hA F W p hΔ hp w692786 w619423
  have ha := (w970875 W S w081924).trans (w926096 S hS)
  have hl := w558809 hD
  have hB : (0 : ℝ) ≤ w809979 A (finrank ℚ F) := Nat.cast_nonneg _
  unfold w092971
  push_cast
  nlinarith

end w387988.w593100
