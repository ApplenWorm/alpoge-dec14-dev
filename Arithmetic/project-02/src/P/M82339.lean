import P.M50856

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v746865
open w772194 (v506607)

private lemma w599539 {X : Type} {n : ℕ} (U : w166840 X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.v296260 g ≤ U.v296260 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma w135009 {X : Type} {n : ℕ} (U : w166840 X n) {s : Set (v506607 n)}
    (hs : MeasurableSet s) (σ : v506607 n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.v296260 g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.v288850 ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.v288850 ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.v296260 g := setLIntegral_le_lintegral _ _

private lemma w048824 (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma w121150 {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem w464797 : w788275 := by
  intro w727006 mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, w760782, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M w183258 ρ τ hπ hf hM hρ w856923 w724196 hτ w330331
  obtain ⟨w118699, -, hι⟩ := hT
  have hVs : T.V.w169128 := w118699.1
  have w152642 : T.V.w750543 T.J := w118699.2.2.2.2.1.1
  have w173942 : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := w118699.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, w976298, -⟩ := w118699.2.2.1
    intro x hx
    rw [w976298] at hx
    exact hx.1
  obtain ⟨-, w118556, -, w749115, -⟩ := (w727006.change n X U T.V T.J hU w118699).2.2.2 X' π e hπ
  set S := {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = v185148 w183258 ρ ∩ T.v202846 := by
    ext ζ
    exact ⟨fun h => ⟨h.1, w724196 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have w898539 : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : v506607 n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with w517647
  have hden : ∀ ζ ∈ T.v202846, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (w173942 _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have w995398 : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (v185148 w183258 ρ ∩ T.v202846) := w118556 f hf _ _ hτ
    have w205146 : DifferentiableOn ℂ (T.J ∘ T.ι) T.v202846 := w152642 _ _ hι
    refine (hfτ.mul (((w205146.mono inter_subset_right).mul (w760782.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [w517647, div_eq_mul_inv]
  have w460637 := mean n w183258 ρ T.V.Δ F hρ w856923.2 w995398
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with w799495
  have w684597 : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (w727006.w793227 n X' (U.pull π) (w727006.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have w380577 : ContinuousOn T.J T.V.Ω := (w727006.w793227 n X T.V hVs).2.2.2.2.2.1 T.J w152642
  have w228550 : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (w380577 (π z) hz).comp (w684597 z hz).continuousWithinAt fun _ hw => hw
  have w650744 : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (w684597 z hz).continuousWithinAt fun _ hw => hVU hw
  have w783857 : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div w228550 fun z hz => w173942 _ hz).norm.pow 2).mul w650744.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ v185148 w183258 ρ ∩ T.v202846 := hS ▸ hζ
    have w491568 := (hK ζ hζ'.2).1
    rw [w048824, w799495, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [w517647, w330331 ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (w121150 w491568 (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have w998494 : (T.V.pull π).v296260 g ≤ M := by
    rw [w749115 g w783857]
    refine le_trans (w599539 _ fun z => ?_) hM
    rw [w048824, w048824, w799495, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases w632629 : T.J (π z) = 0
    · rw [w632629, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' w898539 hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (w135009 (T.V.pull π) w898539 τ (hS ▸ hτ.2.2) g).trans w998494
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F w183258‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (w460637.trans hint)
  have w667311 := (w121150 (hK w183258 w856923).1 (hK w183258 w856923).2).2
  have hfeq : ‖f (τ w183258)‖ ^ 2 = ‖F w183258‖ ^ 2 * (‖T.J (T.ι w183258)‖ ^ 2 * ‖l w183258‖ ^ 2) := by
    have : f (τ w183258) = F w183258 * (T.J (T.ι w183258) * l w183258) := (div_mul_cancel₀ _ (hden w183258 w856923)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ w183258)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F w183258‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι w183258)‖ ^ 2 * ‖l w183258‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι w183258)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι w183258)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left w667311 (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι w183258)) * ‖T.J (T.ι w183258)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end w439130.w705092.v746865
