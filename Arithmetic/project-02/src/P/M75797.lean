import P.M77721
import P.M53480

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w200227

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

omit [TopologicalSpace X] in
private theorem w599539 {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.v296260 g ≤ U.v296260 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem w159767 {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.v296260 (fun x => c * g x) = c * U.v296260 g := by
  simp only [w166840.v296260, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem w347693 (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem w729174 (sh : w742713) (hU : U.w169128) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.w750543 f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem w420521 (sh : w742713) (hU : U.w169128) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.v124024 w) : Set (X → ℂ)) = U.v124024 w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨w244508 0, fun _ _ => rfl, by simp [w166840.v296260]⟩
  | add f g _ _ hf hg =>
    refine ⟨w276603 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.v296260 (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.v296260 (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := w599539 fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (w347693 _ _) _
      _ = 2 * (U.v296260 (fun x => ‖f x‖ₑ ^ 2 * w x) + U.v296260 fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [w159767 ENNReal.ofNat_ne_top]
          simp only [w166840.v296260, ENNReal.tsum_add]
          rw [lintegral_add_left (w100486 sh hU (w729174 sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨w772980 (w244508 c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [w159767 hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem w776186 (φ : X → ℝ) : (Submodule.span ℂ (U.v832321 φ) : Set (X → ℂ)) = U.v832321 φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨w244508 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, w029106, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨w276603 hf hg, fun x hx => by simp [w029106 x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, w029106, C, hC⟩ := hf
    refine ⟨w772980 (w244508 c) hf, fun x hx => by simp [w029106 x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem w104725 (sh : w742713) (hU : U.w169128) :
    U.v296260 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (v506607 n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (v506607 n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (v506607 n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (w599539 fun x => ?_) ((w986615 sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [w166840.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (w754003 _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [w970712 (U.p x)]

end w200227

open w200227 in
theorem w447579 : w731782 := by
  intro sh n X _ U hU
  refine ⟨⟨v967968 hU, v269802 sh hU, v430694 hU, ?_⟩,
    fun w hw => w420521 sh hU hw, w776186, w104725 sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := w671793 sh hU
  exact ⟨μ, w198347 sh hU hμ, w429644 sh hU hμ,
    fun g hg => ⟨w100486 sh hU hg, hμ g hg⟩⟩

end w439130.w705092.v776857
