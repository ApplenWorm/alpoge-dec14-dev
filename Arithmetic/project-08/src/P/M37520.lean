module
public import P.M59607
import P.M06849

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module PowerSeries Height

private def w159316 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma w983430 (k : ℕ) : 0 < w159316 k := by
  unfold w159316
  positivity

private lemma w993588 (k : ℕ) : log (w159316 k : ℝ) = 2 ^ k * log 2 := by
  unfold w159316
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma w075207 {k p : ℕ} (hp : w159316 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (w159316 k : ℝ) := by exact_mod_cast w983430 k
  have hle : (w159316 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← w993588]
  exact Real.log_le_log hpos hle

private lemma w384709 {p : ℕ} (hp : w336002 ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : w159316 160 ≤ p := hp
  have h1 := w075207 hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma w474960 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have w619250 : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have w463900 : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← w619250, w439130.w056416.w469177]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, w463900, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma w684110 {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : w420111 (W.baseChange L) = algebraMap F L (w420111 W) := by
  rw [w420111, w420111, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma w663339 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (w911673 : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have w558977 : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have w771970 : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact w911673
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm w558977 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' w771970) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, w911673, h2]
  simp

private lemma w091457 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (w911673 : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (w337904 : w.valuation L (j - j₀) < 1) : w698702 w (j * (j - 1728)) = w698702 w (j - j₀) := by
  have h1728 := w663339 w w911673
  rcases hj0 with rfl | rfl
  · have w005232 : w.valuation L j < 1 := by simpa using w337904
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact w005232), h1728]
    simp only [w698702, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have w005232 : w.valuation L (j - 1728) < 1 := by simpa using w337904
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact w005232), h1728]
    simp only [w698702, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma w766220 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * w698702 w s ≤ w698702 w z := by
  have w483633 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact w483633 (le_antisymm (h0 ▸ h) zero_le)
  have w463900 := (WithZero.log_le_log w483633 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at w463900
  simp only [w698702]
  linarith

private lemma w998283 {L : Type} [Field L] [NumberField L] (w361248 : w444238)
    (w960514 : w864648) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), w057407 p j₀ u ∧ w650034 (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : w558805 H P) (w307406 : w369014 p M P)
    (w713276 : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (w698702 w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (w361248 L _ S w713276)
  obtain ⟨j₀, u, φ, w098827, w691869, w911673, w337904, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := w098827
    · exact Or.inr h.1
    · exact Or.inl h.1
  have w157548 := w307406 L j₀ u φ w098827 w691869
  have w107972 := w960514 L w P H M j₀ φ j j' hP w157548 hint w337904 hcong
  have w472461 := w766220 w M w713276 w107972
  rw [w091457 w j j₀ w911673 hj0 w337904]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast w472461

private lemma w137383 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have w463900 : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have w104099 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have w491648 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at w463900 ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma w228364 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have w463900 : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have w308160 : 0 ≤ l := le_trans (by positivity) hl
  have w667311 : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have w491648 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right w667311 w308160
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have w238474 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma w528416 (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have w308160 : 0 ≤ l := le_trans (by positivity) hl
  have w463900 : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) w308160
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma w686366 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have w911673 : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm w911673 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem w855319 : w837925 := by
  intro w465117 hAC w631487 w571516 w077124 w361248 w432594 w008638 w570170 w960514 hCB w624850 w962639 w051453 w208019 w271495 F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases w740289 : ht (w420111 W) ≤ log p ^ 3
  · exact Or.inl w740289
  right
  have hl := w384709 hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have w729210 : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, w327331, hBc, w500740⟩ := w570170 hAC w432594 w008638 p hp hpc
  obtain ⟨A, w057948, w539986, hAv, hAB⟩ := w962639 hAC w631487 w571516 w432594 w008638 hCB w624850 p B hp hpc hB0 w327331
  clear hpc
  have w159769 : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (w420111 W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp w740289]
  have w610183 : w420111 (W.baseChange L) = algebraMap F L (w420111 W) := w684110 W
  have w701094 : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have w937123 : ht (algebraMap F L (w420111 W)) = ht (w420111 W) := w474960 F L (w420111 W)
  have w646347 : ht (w213862 (W.baseChange L) p T) ≤ ht (w420111 W) + 100 * log p := by
    have := w465117 L (W.baseChange L) p T w701094 hp w729210 hT
    rwa [w610183, w937123] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), w057407 p j₀ u ∧
      w650034 (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (w420111 W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (w213862 (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (w420111 W) - j₀)) ≤
          w.valuation L (algebraMap F L (w420111 W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := w077124 F L W p T w ξ hΔ hp w729210 hT hξ (hS w hw)
    rw [w610183] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, w686366 w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (w698702 w (algebraMap F L (w420111 W * (w420111 W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (w698702 w (algebraMap F L (w420111 W) *
        (algebraMap F L (w420111 W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have w795580 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w869464 : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → w558805 H P → w369014 p M P →
      MvPolynomial.aeval ![algebraMap F L (w420111 W), w213862 (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (w698702 w (algebraMap F L (w420111 W) * (algebraMap F L (w420111 W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (w420111 W) + (ht (w420111 W) + 100 * log p))) / M := by
    intro P M D H hM hH w513159 hPc w403388 w713276
    have w456038 := w998283 w361248 w960514 p M H P _ _ S hS' hPc w403388 w713276
    have w475049 := w271495 L P D H (algebraMap F L (w420111 W)) (w213862 (W.baseChange L) p T) hH w513159 hPc
    rw [w937123] at w475049
    have w303567 : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (w420111 W), w213862 (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (w420111 W), w213862 (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have w824431 : ht (MvPolynomial.aeval
        ![algebraMap F L (w420111 W), w213862 (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (w420111 W) + (ht (w420111 W) + 100 * log p)) :=
      w475049.trans (by nlinarith [w646347])
    rw [div_le_div_iff₀ w795580 hMr]
    nlinarith [mul_le_mul_of_nonneg_left w824431 w795580.le]
  have w259668 : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := w327331 i; omega
  have w119855 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have w775326 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases w670538 : MvPolynomial.aeval ![algebraMap F L (w420111 W), w213862 (W.baseChange L) p T] B = 0
  · by_cases w279884 : MvPolynomial.aeval
        ![algebraMap F L (w420111 W), w213862 (W.baseChange L) p T] A = 0
    · exfalso
      have w983685 : w558805 ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, w029106, w596599, hfz⟩ := w208019 A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) w775326 hAB w057948
        (fun i => (w259668 i).trans (by norm_num)) w539986 w983685
      have w316654 := hfz L _ _ w279884 w670538
      have w369937 : Polynomial.aeval (w420111 W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact w316654
      have w432456 := w051453 F f (w420111 W) w029106 w369937
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr w029106
      have w533691 : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have w463900 := Real.log_le_log w533691 w596599
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at w463900
      push_cast at w463900
      have := w528416 (log p) hl
      norm_num at this w463900
      linarith [not_le.mp w740289]
    · refine (w869464 A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) w775326 w057948 w539986 hAv w279884).trans ?_
      rw [Real.log_pow]
      push_cast
      have := w228364 (ht (w420111 W)) (log p) hl hpos
      linarith
  · refine (w869464 B (10 ^ 9) 99999 _ (by norm_num) w119855 w259668 hBc w500740 w670538).trans ?_
    rw [Real.log_pow]
    push_cast
    have := w137383 (ht (w420111 W)) (log p) hl hpos
    linarith

end

end w387988
