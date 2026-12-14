module

public import P.M41889
public import P.M17872
public import P.M91135
public import P.M47271
public import P.M43210
public import P.M91076
public import P.M38030
public import P.M96020
public import P.M71721
public import P.M32731
public import P.M91008
public import P.M72443
public import P.M12678

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w440283

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem w935335 (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    w858600 h η (w716736 A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [w858600, w189047.w321324, hμ, ↓reduceIte, w716736, w773381, w189047.w225257]

theorem w487108 (P : σ → w189047) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : w858600 h η P α j μ = 0 := by
  simp [w858600, w189047.w321324, not_lt.2 hμ]

theorem w730110 (e : w561867 Pl w776805 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    w858600 h η (w352927 e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then w858600 h η (w716736 A f) (e.up π) j μ - w561867.v054334 h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else w858600 h η (w716736 A f) (e.up π) j μ := by
  simp only [w858600, w189047.w321324, hμ, ↓reduceIte, w352927, w561867.w203862, w561867.up, Equiv.symm_apply_apply]

theorem w080546 (e : w561867 Pl w776805 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    w858600 h η (w352927 e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then w858600 h η (w716736 A f) (e.lo π) j μ + w561867.v054334 h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else w858600 h η (w716736 A f) (e.lo π) j μ := by
  simp only [w858600, w189047.w321324, hμ, ↓reduceIte, w352927, w561867.w203862, w561867.lo, Equiv.symm_apply_apply]
  rfl


theorem w973802 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have w491374 : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log w491374] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log w491374, div_le_iff₀ hh] at this
    linarith

theorem w061648 {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (w119855 : H * Real.exp (-η) < μ) (w775326 : μ ≤ H)
    (w361661 : H ≤ 1.9 * h) (w605702 : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have w740422 : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have w239113 : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have w152520 : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) w740422.le
  · rw [div_le_iff₀ w740422]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem w871858 {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have w217079 : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have hh : 0 < h := lt_of_lt_of_le w217079 hH.w318159
  have hη := hH.w890138
  obtain ⟨hb1, hb2⟩ := w973802 hh hη hμ
  rw [← hκ] at hb1 hb2
  have w671926 : A ≠ 0 := by
    intro h0
    have := hH.w904357
    rw [h0] at this
    norm_num at this
  have w713276 : w716736 A f (e.up π) j κ ≠ 0 := by
    simp only [w716736, w773381, w189047.w225257, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact w671926
  obtain ⟨w532320, w578897⟩ := (hH.ok (e.up π)).2.2.2 j κ w713276
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.w079639 _ _)
  have w037248 : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.w274595 w532320
  have w215903 : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast w578897
  have w603626 : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg w037248 hη.le)
  have w347995 : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right w215903 hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem w787222 {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • w858600 h η (w716736 A f) (e.up π) - Cone.w518974 k (t • w858600 h η (w716736 A f) (e.up π))
        (t • w858600 h η (w716736 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (w858600 h η (w352927 e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • w858600 h η (w716736 A f) (e.up π) - Cone.w518974 k (t • w858600 h η (w716736 A f) (e.up π))
        (t • w858600 h η (w716736 A f) (e.lo π)))) j μ ≠ w858600 h η (w352927 e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have w217079 : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have w846707 : t ≠ 0 := ne_of_gt hH.w162176
  have w932457 : 0 ≤ η / 4 := by linarith [hH.w890138]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.w518974]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [w487108 _ hμ, w932457]
  rw [w730110 e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, w122094, w874665, w361661, w289171, w840798⟩ := w871858 hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with w736681
    have w671926 : A ≠ 0 := by
      intro h0
      have := hH.w904357
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.w904357
    have hX : w858600 h η (w716736 A f) (e.up π) j μ = A := by
      rw [w935335 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : w858600 h η (w716736 A f) (e.lo π) j μ = 0 := by
      rw [w935335 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have w713276 : ¬ (t * A = t * 0) := by simp [w846707, w671926]
    rw [if_neg w713276]
    have w532320 : (0 : ℝ) < k := by have := hH.w354613; exact_mod_cast (by omega : 0 < k)
    have w605702 := hH.w193262
    have w508921 := hH.w571296
    have hh : 0 < h := lt_of_lt_of_le w217079 hH.w318159
    have w800729 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have w238581 : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, w800729, NNReal.coe_mul, div_le_iff₀ w532320]
      nlinarith
    have w402477 : ((w561867.v054334 h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [w561867.v054334, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have w230110 : w561867.v054334 h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, w402477, div_le_iff₀ (by linarith)]
      nlinarith
    have w107972 : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - w561867.v054334 h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub w238581, NNReal.coe_sub w230110, w800729, w402477, NNReal.coe_inv, NNReal.coe_mul, w605702]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := w061648 hh hH.w890138 w289171 w840798 w361661 w508921
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [w107972, abs_of_nonneg hg0]
    exact hg1
  · have heq : w858600 h η (w716736 A f) (e.up π) j μ = w858600 h η (w716736 A f) (e.lo π) j μ := by
      rw [w935335 A f hμ, w935335 A f hμ]
      congr 1
      have w618899 := hH.w284285 π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 w618899.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, w846707, w932457]

theorem w020614 {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • w858600 h η (w716736 A f) (e.lo π) + Cone.w518974 k (t • w858600 h η (w716736 A f) (e.up π))
        (t • w858600 h η (w716736 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (w858600 h η (w352927 e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • w858600 h η (w716736 A f) (e.lo π) + Cone.w518974 k (t • w858600 h η (w716736 A f) (e.up π))
        (t • w858600 h η (w716736 A f) (e.lo π)))) j μ ≠ w858600 h η (w352927 e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have w217079 : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have w846707 : t ≠ 0 := ne_of_gt hH.w162176
  have w932457 : 0 ≤ η / 4 := by linarith [hH.w890138]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.w518974]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [w487108 _ hμ, w932457]
  rw [w080546 e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, w122094, w874665, w361661, w289171, w840798⟩ := w871858 hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with w736681
    have w671926 : A ≠ 0 := by
      intro h0
      have := hH.w904357
      rw [h0] at this
      norm_num at this
    have hX : w858600 h η (w716736 A f) (e.up π) j μ = A := by
      rw [w935335 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : w858600 h η (w716736 A f) (e.lo π) j μ = 0 := by
      rw [w935335 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have w713276 : ¬ (t * A = t * 0) := by simp [w846707, w671926]
    rw [if_neg w713276]
    have w532320 : (0 : ℝ) < k := by have := hH.w354613; exact_mod_cast (by omega : 0 < k)
    have w605702 := hH.w193262
    have w508921 := hH.w571296
    have hh : 0 < h := lt_of_lt_of_le w217079 hH.w318159
    have w800729 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have w402477 : ((w561867.v054334 h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [w561867.v054334, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have w107972 : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + w561867.v054334 h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, w800729, w402477, NNReal.coe_inv, NNReal.coe_mul, w605702]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := w061648 hh hH.w890138 w289171 w840798 w361661 w508921
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [w107972, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : w858600 h η (w716736 A f) (e.up π) j μ = w858600 h η (w716736 A f) (e.lo π) j μ := by
      rw [w935335 A f hμ, w935335 A f hμ]
      congr 1
      have w618899 := hH.w284285 π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 w618899.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, w846707, w932457]

end w920300.w440283
