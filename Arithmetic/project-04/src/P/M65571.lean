module
public import P.M68758
public import P.M31878
public import P.M73797

@[expose] public section

namespace w017667

open NumberField IsDedekindDomain Real Module w351061

variable {F : Type} [Field F] [NumberField F]

private theorem w696710 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v w573381 h
    have w472461 : w698702 v x ≠ 0 := (w631394 v hx).mpr w573381
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [w342245 v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr w472461) h

private theorem w451559 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem w040570 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (w911673 : 6 ∣ n)
    (w867565 : (n : 𝓞 F) ∉ v.asIdeal) : w698702 v (1728 : F) = 0 := by
  have h := w294002 v w867565 (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd w911673 6))
  exact_mod_cast h

private theorem w384265 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (w911673 : 6 ∣ n)
    (w867565 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    w698702 v (j / 1728) = w698702 v j := by
  have h := w241310 v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), w040570 w911673 w867565, zero_add, eq_comm] at h

private theorem w093359 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (w911673 : 6 ∣ n)
    (w867565 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    w698702 v (j / 1728 - 1) = w698702 v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := w241310 v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [w040570 w911673 w867565, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem w304604 {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem w815677 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (w911673 : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (w573381 : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (w698702 v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (w967502 n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (w321388 n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (w698702 v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (w698702 v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-w698702 v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := w451559 v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := w967502 n j)
    (fun w _ => w451559 (F := F) w) v
  have hP := Set.indicator_nonneg (s := w321388 n M j)
    (fun w _ => w451559 (F := F) w) v
  have w143865 := h0 (w698702 v (n : F))
  have ha0 := h0 (w698702 v (j / 1728))
  have w055743 := h0 (w698702 v (j / 1728 - 1))
  have hc0 := h0 (-w698702 v (j / 1728))
  have w773225 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) w055743
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases w867565 : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := w209615 v hn w867565
    have h2 : L ≤ ((max (w698702 v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ w698702 v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have w110581 := w384265 w911673 w867565 hj0
  have w246939 := w093359 w911673 w867565 hj1
  have hab : w698702 v (j / 1728) ≠ 0 ∨ w698702 v (j / 1728 - 1) ≠ 0 := by
    rcases w573381 with w573381 | w573381
    · exact Or.inl ((w631394 v hx0).mpr w573381)
    · exact Or.inr ((w631394 v hx1).mpr w573381)
  rcases lt_trichotomy (w698702 v (j / 1728)) 0 with ha | ha | ha
  · by_cases w387345 : -w698702 v (j / 1728) < M
    · have hmem : v ∈ w321388 n M j := ⟨w867565, by rw [← w110581]; omega, by rw [← w110581]; exact w387345⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-w698702 v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply w304604 hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -w698702 v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < w698702 v (j / 1728 - 1) :=
      lt_of_le_of_ne (w802712 v ha.ge) (Ne.symm hb)
    by_cases hb2' : w698702 v (j / 1728 - 1) = 1
    · have hmem : v ∈ w967502 n j := ⟨w867565, Or.inr (Or.inr (by rw [← w246939]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (w698702 v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply w304604 (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ w698702 v (j / 1728 - 1))
      linarith
  · by_cases w158765 : w698702 v (j / 1728) ≤ 2
    · have hmem : v ∈ w967502 n j := by
        refine ⟨w867565, ?_⟩
        rw [← w110581]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (w698702 v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply w304604 (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ w698702 v (j / 1728))
      linarith

theorem w384136 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (w911673 : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    w647290 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + w235342 (w967502 n j) +
      w235342 (w321388 n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((w696710 hx0).union (w696710 hx1)).subset
      fun v w573381 => w573381
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have w239852 : w647290 x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold w647290
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have w696798 : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      w235342 E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold w235342
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have w695223 : w967502 n j ⊆ S := by
    rintro v ⟨w867565, w573381⟩
    have w110581 := w384265 w911673 w867565 hj0
    have w246939 := w093359 w911673 w867565 hj1
    rcases w573381 with w573381 | w573381 | w573381
    · exact Or.inl ((w631394 v hx0).mp (by rw [w110581, w573381]; norm_num))
    · exact Or.inl ((w631394 v hx0).mp (by rw [w110581, w573381]; norm_num))
    · exact Or.inr ((w631394 v hx1).mp (by rw [w246939, w573381]; norm_num))
  have w572634 : w321388 n M j ⊆ S := by
    rintro v ⟨w867565, w573381, -⟩
    have w110581 := w384265 w911673 w867565 hj0
    exact Or.inl ((w631394 v hx0).mp (by rw [w110581]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (w698702 v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (w967502 n j).indicator L v +
      ∑ v ∈ T, (w321388 n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (w698702 v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (w698702 v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-w698702 v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v w573381 =>
      w815677 hj0 hj1 w911673 hn hM v ((hS.mem_toFinset).mp w573381)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (w698702 v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← w880920 hn]
    exact w548068 hn' T
  have h2 : ∑ v ∈ T, ((max (w698702 v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact w548068 hx0 T
  have h3 : ∑ v ∈ T, ((max (w698702 v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact w548068 hx1 T
  have h4 : ∑ v ∈ T, ((max (-w698702 v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact w533807 hx0 T
  have w110434 := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (w967502 n j).indicator L v =
      w235342 (w967502 n j) * finrank ℚ F := by
    rw [w696798 _ w695223, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (w321388 n M j).indicator L v =
      w235342 (w321388 n M j) * finrank ℚ F := by
    rw [w696798 _ w572634, div_mul_cancel₀ _ hd.ne']
  have hsub := w654990 x
  have hmid : w647290 x ≤ log n + w235342 (w967502 n j) +
      w235342 (w321388 n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [w239852, div_le_iff₀ hd]
    have w977972 := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have w157548 : ht x ≤ ht j + log 1728 := by
    have h := w511694 j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left w157548 hc
  have w889257 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have w308160 : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have w839396 := mul_le_mul_of_nonneg_right w889257 w308160
  have w463900 : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end w017667
