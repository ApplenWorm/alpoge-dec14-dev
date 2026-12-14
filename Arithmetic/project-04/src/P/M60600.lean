module
public import P.M96549
public import P.M52198
public import P.M67034
public import P.M87176
public import P.M38674
public import P.M50190
public import P.M86820

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma w277442 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : w891620 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have w588651 := congrArg Complex.im h0
    have w795422 := congrArg Complex.re h0
    simp at w588651 w795422
    have hc : g 1 0 = 0 := by
      rcases w588651 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using w795422
    have w557112 := g.2
    rw [Matrix.det_fin_two] at w557112
    simp [hc, hd] at w557112
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma w094877 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : w891620 X τ σ)
    (hY : w891620 Y σ ρ) : w891620 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma w115304 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : w891620 A τ τ) : w891620 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  w094877 (w094877 (w277442 g⁻¹ (inv_smul_smul g τ)) h) (w277442 g rfl)

variable {F : Type} [Field F] [NumberField F]

private lemma w032319 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : w698702 v x = 1) : v.valuation F x < 1 := by
  unfold w698702 at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma w183794 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : w698702 v x = 0) : v.valuation F x = 1 := by
  unfold w698702 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma w505965 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : w698702 q x = 0) :
    w698702 w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold w698702
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, w183794 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma w234417 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma w174183 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, w698702 q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have w573381 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [w698702, w573381], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, w573381]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
private lemma w373793 (hT : w434199) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, w266749 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (w976501 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = w996617 p)
    (w672386 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      (∃ x : M, ιM x = w949631 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = w258430 k p * w709496 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : w698702 q ϖ = 1) (w010919 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : w420111 W ≠ 0 ∧ w420111 W ≠ 1728 ∧ w698702 q (w420111 W) = 0 ∧ w698702 q (w420111 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (w632122 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (w067073 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (w632122.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ w891620 A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = w632122 ∧ ιM j₀ = w949631 τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (w420111 W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = w258430 k p * w709496 k p v τ₀ ∧
        w'.valuation M (algebraMap L M (w520342 k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, w807303, w095346, w005232⟩ := w608637 hT ι l hl w356582 ιM w976501
    (fun τ₀ A h₁ h₂ => (w672386 τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (w420111 W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have w337904 : w'.valuation M (algebraMap L M (algebraMap K L (w420111 W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (w420111 W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans w005232).trans_lt w010919)
  have w602861 : q.valuation K (w420111 W) ≤ 1 := (w183794 hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := w619366 hT ι p W e he τ hτ hΔ l hl w356582 w159769 ιM w976501 hζ
    (fun τ₀ A h₁ h₂ => (w672386 τ₀ A h₁ h₂).2) q hq w hw w' hw' w602861 τ₀ A hA w807303 j₀ w095346 w337904
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = w949631 (g • τ₀) := w095346.trans ((hT.w084097.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', w160733, w148408, w474020⟩ := w682750 hT ι p hp W e he τ hτ hΔ l hl
    w356582 w159769 ιM w976501 q hq w hw w' hw' hj σ hσ w632122 w067073 (g • τ₀) _ hA₁ (w115304 g w807303) j₀ hj₁ w337904 hg
  exact ⟨g • τ₀, A', j₀, w160733, w148408, w474020, hj₁, w005232, hg⟩

private lemma w760477 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (w159769 : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have w254759 : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have w754179 : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have w783849 : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have w206190 : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 w254759
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 w754179
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [w783849, w206190, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := w807303
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have w795422 : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have w588651 : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have w437290 : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 w588651).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * w795422 + ((a : ℝ) - d - 2 * c * τ₀.re) * w437290
  have w348618 : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have w440798 : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have w732115 : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have w987086 : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast w159769
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have w532320 : u ^ 2 + 4 * b' * c' = 0 := by
    rw [w732115] at w348618 w440798
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [w732115, w532320, mul_zero]
  have hc0 : c = 0 := by
    have h0 : (-4 * (c : ℝ) ^ 2 * τ₀.im ^ 2) = 0 := by rw [← hD, hD0, Int.cast_zero]
    have : (c : ℝ) = 0 := by
      have hy2 : τ₀.im ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      have : (c : ℝ) ^ 2 = 0 := by
        have := mul_eq_zero.1 h0
        rcases this with h | h
        · have := mul_eq_zero.1 h
          rcases this with h | h
          · norm_num at h
          · exact h
        · exact absurd h hy2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact_mod_cast this
  have w983912 : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at w437290; push_cast at w437290; linarith
    exact_mod_cast this
  have w055743 : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, w983912] at w795422; push_cast at w795422; linarith
    exact_mod_cast this
  rw [hc0, w055743, w983912] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem w718950 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, w266749 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p) (w491648 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : w420111 W ≠ 0 ∧ w420111 W ≠ 1728 ∧ w698702 q (w420111 W) = 0 ∧ w698702 q (w420111 W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, w614896, w479179, ιM, w976501, hζ, w672386⟩ := w248295 hT ι p l hl
  obtain ⟨w', hw'⟩ := w234417 (M := Mf) w
  obtain ⟨ϖ, hϖ, w010919⟩ := w174183 q w hw w' hw'
  obtain ⟨τ₀, A', j₀, w557112, w120650, w428092, -⟩ := w373793 hT ι p hp W hΔ e he τ hτ l hl
    w356582 w159769 ιM w976501 hζ w672386 q hq w hw w' hw' ϖ hϖ w010919 hj σ hσ M hM
  have w618899 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have w144314 : 3 * l < p := by exact_mod_cast w491648.trans_le w618899
  have w314317 : 4 * l < p ^ 2 := by nlinarith
  exact w760477 hl w314317 w557112 w120650 s (w428092.trans hs)

open Classical in
theorem w573464 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, w266749 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (w150613 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p)
    (w491648 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (w420111 (W i) = 0 ∧ l % 3 = 1) ∨ (w420111 (W i) = 1728 ∧ l % 4 = 1) ∨
      (w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 ∧ w698702 q (w420111 (W i)) = 0 ∧ w698702 q (w420111 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (w353262 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    w100872 p A N ρ (algebraMap K L (w420111 (W 0))) (algebraMap K L (w420111 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, w420111 (W i) = 0 ∨ w420111 (W i) = 1728
  · exact w793799 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ w150613 l hl
      w356582 w159769 w491648 q hq hj w hw hs σ hσ M hM w353262
  have hgen : ∀ i, w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 ∧ w698702 q (w420111 (W i)) = 0 ∧
      w698702 q (w420111 (W i) - 1728) = 0 := by
    intro i
    have hi : w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, w614896, w479179, ιM, w976501, hζ, w672386⟩ := w248295 hT ι p l hl
  obtain ⟨w', hw'⟩ := w234417 (M := Mf) w
  obtain ⟨ϖ, hϖ, w010919⟩ := w174183 q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have w169087 : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      w698702 w ρ := by
    rcases w353262 with h | ⟨hW, w020018, hx, a, c, J, w181546, w988621, w632629, w380577⟩
    · have w124573 := fun i => w373793 hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl w356582 w159769 ιM w976501 hζ w672386 q hq w hw w' hw' ϖ hϖ w010919 (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ w557112 w120650 w428092 w095346 w005232 hmt using w124573
      obtain ⟨X₀, w640087, w619434⟩ := w319191 hT p l hl w491648 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (w557112 0) (w557112 1) (w120650 0) (w120650 1) ψ (hψ ▸ ht) (Or.inl (by rw [w428092 0, w428092 1]; exact h))
      exact w018271 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ w150613 l hl w356582 w159769 ιM w976501 hζ w672386
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' w557112 w120650 j₀ w095346 w005232 hmt X₀ w640087 _
        (fun k w578897 hk => w619434 k w578897 (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, w557112, w120650, w428092, w095346, w005232, hmt⟩ := w373793 hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl w356582 w159769 ιM w976501 hζ w672386 q hq w hw w' hw' ϖ hϖ w010919 (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, w640087, w619434⟩ := w319191 hT p l hl w491648 τ₀ τ₀ A' A' w557112 w557112 w120650 w120650 ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, w181546, w988621, w632629, by rw [w428092]; exact w380577⟩)
      have hwv : ∀ (k : Fin 3) v, w520342 k p (W 1) (e 1 v) = w520342 k p (W 0) (e 0 v) := by
        intro k v
        simp only [w520342, ← hx v, hW]
      refine w018271 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ w150613 l hl w356582 w159769 ιM w976501 hζ w672386
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => w557112) (fun _ => w120650)
        (fun _ => j₀) (fun _ => w095346) ?_ ?_ X₀ w640087 _ (fun k w578897 hk => w619434 k w578897 (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨w005232, ?_⟩
        simpa only [hW] using w005232
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v w573381 => ?_⟩
        rw [hwv]
        exact hmt k v w573381
  unfold w100872 w642484
  rw [w505965 q w hw (hgen 0).2.2.1, w505965 q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert w169087 using 1
  ring

end w387988
