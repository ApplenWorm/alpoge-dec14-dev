module

public import P.M92196

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma w552000 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma w466381 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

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

private lemma w019108 (hR : w389638) (hT : w862766) (w513829 : w539451) :
    w188678 := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := w513829 (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp w692786 w619423 ↦ ?_⟩
  have hl := w466381 (F := F)
  have w929143 := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := w552000 (w420111 W)
  have w489504 := hC F W p hΔ hp (by omega) w619423
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ w692786
  have w762077 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have w973865 := mul_le_mul_of_nonneg_right w762077 hh
  have w144644 : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have w138681 : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have w875815 : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem w333223 : w666607 := by
  intro hR hT w513829
  have w690977 := w019108 hR hT w513829
  refine ⟨w690977, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := w690977 (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with w332491
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, w692786, w619423⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp w692786 w619423
  have hS' := w970875 W S hS
  have w774704 : ht (w420111 W) ≤ B := by rw [w332491]; linarith
  exact (div_le_iff₀' hd).mp w774704

end w387988
