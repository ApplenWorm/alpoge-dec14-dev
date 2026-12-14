module

public import P.M31764

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w114978

theorem w581484 {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (μ : Measure E)
    [SigmaFinite μ]
    (f : ι → E → ℝ) (h₀ : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (f i) μ) :
    (Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun ω => ENNReal.ofReal (∏ i, f i (ω i)) := by
  haveI := fun i => isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun i => (hf i).restrict)
      (.of_forall fun ω => Finset.prod_nonneg fun i _ => h₀ i _),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h₀ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hf i).restrict (.of_forall (h₀ i))]

variable {B : Type} [Fintype B]

def w643548 (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
def v434556 (j : B → ℕ) (κ : ℝ) (ω : v080436 B) : ℝ := ∏ β, w643548 (j β) κ (ω β)

theorem w019505 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 < ((i : ℝ) + 1) * κ := by
  positivity

theorem w080250 (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    w733344 j κ = (volume : Measure (v080436 B)).withDensity fun ω => ENNReal.ofReal (v434556 j κ ω) := by
  refine (congrArg Measure.pi (funext fun β => ?_)).trans
    (w581484 (f := fun β => w643548 (j β) κ) _
      (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      fun _ => (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _))
  rw [gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 (w019505 _ hκ)).ne', gaussianPDF_def,
    prod_withDensity (measurable_gaussianPDFReal _ _).ennreal_ofReal
      (measurable_gaussianPDFReal _ _).ennreal_ofReal, ← Measure.volume_eq_prod]
  simp only [w643548, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem w462690 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    w643548 i κ u =
      (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  simp only [w643548, gaussianPDFReal, Real.coe_toNNReal _ (w019505 i hκ).le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by have := w019505 i hκ; positivity),
    ← Real.exp_add]
  congr 2
  ring

theorem w430386 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < w643548 i κ u := by
  have w573381 := (Real.toNNReal_pos.2 (w019505 i hκ)).ne'
  exact mul_pos (gaussianPDFReal_pos _ _ _ w573381) (gaussianPDFReal_pos _ _ _ w573381)

theorem w792971 (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    w643548 i (σ ^ 2) (A * σ, 0) = w643548 i 1 (A, 0) / σ ^ 2 := by
  rw [w462690 i (by positivity), w462690 i one_pos]
  field_simp
  ring_nf
  congr 2
  field_simp

theorem w433083 (i : ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hA : 0 ≤ A) (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ) {u : ℝ × ℝ}
    (h₁ : |u.1 - A| ≤ 4 * N) (h₂ : |u.2| ≤ 4 * N) :
    ∃ t, |t| ≤ 5 * ε ∧ w643548 i κ u = w643548 i κ (A, 0) * Real.exp t := by
  have w573381 : κ ≤ (i + 1) * κ :=
    le_mul_of_one_le_left hκ.le (by linarith [i.cast_nonneg (α := ℝ)])
  have w961853 : 0 < (i + 1) * κ := w019505 i hκ
  refine ⟨-(u.1 ^ 2 - A ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ)), ?_, ?_⟩
  · have a := abs_le.1 h₁
    have b := abs_le.1 h₂
    have h₃ : ε ^ 2 * κ ≤ ε * κ / 100 := by nlinarith [mul_pos hε hκ]
    have h₄ : ε * κ ≤ ε * ((i + 1) * κ) := mul_le_mul_of_nonneg_left w573381 hε.le
    have h₅ : (0 : ℝ) < 2 * ((i + 1) * κ) := by positivity
    rw [abs_div, abs_neg, abs_of_pos h₅, div_le_iff₀ h₅, abs_le]
    constructor <;> nlinarith [mul_nonneg hA (sub_nonneg.2 a.1), mul_nonneg hA (sub_nonneg.2 a.2),
      mul_nonneg (sub_nonneg.2 a.1) (sub_nonneg.2 a.2), mul_nonneg (sub_nonneg.2 b.1)
      (sub_nonneg.2 b.2), sq_nonneg (u.1 - A), sq_nonneg u.2]
  · rw [w462690 i hκ, w462690 i hκ, mul_assoc _ (Real.exp _), ← Real.exp_add]
    congr 2
    ring

theorem w670331 (j : B → ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hA : 0 ≤ A) (hAN : A * N = ε * κ)
    (hN : N ^ 2 ≤ ε ^ 2 * κ)
    {ω : v080436 B} (h : ∀ β, |(ω β).1 - A| ≤ 4 * N ∧ |(ω β).2| ≤ 4 * N) :
    |v434556 j κ ω - v434556 j κ fun _ => (A, 0)| ≤
      10 * Fintype.card B * ε * v434556 j κ fun _ => (A, 0) := by
  have hb : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
  have hε₁ : ε ≤ 1 / 100 := by nlinarith
  choose t ht hd using fun β => w433083 (j β) hκ hε hε₁ hA hAN hN (h β).1 (h β).2
  have hs : |∑ β, t β| ≤ Fintype.card B * (5 * ε) := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun β _ => ht β).trans_eq (by simp))
  have hD : v434556 j κ ω = (v434556 j κ fun _ => (A, 0)) * Real.exp (∑ β, t β) := by
    simp only [v434556, Real.exp_sum, ← Finset.prod_mul_distrib, hd]
  have h₀ : 0 ≤ v434556 j κ fun _ => (A, 0) :=
    Finset.prod_nonneg fun β _ => (w430386 _ hκ _).le
  rw [hD, show ∀ x y : ℝ, x * y - x = x * (y - 1) from fun x y => by ring, abs_mul,
    abs_of_nonneg h₀]
  have := mul_le_mul_of_nonneg_left
    (Real.abs_exp_sub_one_le (hs.trans (by nlinarith [mul_nonneg hb hε.le]))) h₀
  nlinarith [mul_le_mul_of_nonneg_left hs h₀]

theorem w100459 (j : B → ℕ) {κ ϱ η : ℝ} (hκ : 0 < κ) {S : Set (v080436 B)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (h : ∀ ω ∈ S, |v434556 j κ ω - ϱ| ≤ η) :
    |(w733344 j κ).real S - ϱ * volume.real S| ≤ η * volume.real S := by
  have h₀ : ∀ ω, 0 ≤ v434556 j κ ω := fun ω => Finset.prod_nonneg fun β _ => (w430386 _ hκ _).le
  have hm : Measurable (v434556 j κ) := Finset.measurable_prod _ fun β _ =>
    ((measurable_gaussianPDFReal _ _).comp (measurable_fst.comp (measurable_pi_apply β))).mul
      ((measurable_gaussianPDFReal _ _).comp (measurable_snd.comp (measurable_pi_apply β)))
  have hi : IntegrableOn (v434556 j κ) S := Measure.integrableOn_of_bounded (M := η + |ϱ|) hfin
    hm.aestronglyMeasurable (ae_restrict_of_forall_mem hS fun ω hω => by
      rw [Real.norm_eq_abs]
      linarith [h ω hω, abs_sub_abs_le_abs_sub (v434556 j κ ω) ϱ])
  rw [measureReal_def, w080250 j hκ, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h₀),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun ω _ => h₀ ω), mul_comm, ← smul_eq_mul,
    ← setIntegral_const, ← integral_sub hi (integrableOn_const hfin)]
  simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const
    (f := fun ω => v434556 j κ ω - ϱ) hfin.lt_top (by simpa only [Real.norm_eq_abs] using h)

theorem w725267 (j : B → ℕ) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    (w733344 j κ).real {ω | ∃ β, R ≤ (ω β).2} ≤ (∑ β, ((j β : ℝ) + 1)) * κ / R ^ 2 := by
  have hb : ∀ β, (w733344 j κ).real {ω | R ≤ (ω β).2} ≤ ((j β : ℝ) + 1) * κ / R ^ 2 := fun β => by
    have hp : MeasurePreserving (fun ω : v080436 B => (ω β).2) (w733344 j κ)
        (gaussianReal 0 ((j β + 1 : ℝ) * κ).toNNReal) :=
      measurePreserving_snd.comp (measurePreserving_eval (μ := fun β =>
        (gaussianReal 0 ((j β + 1 : ℝ) * κ).toNNReal).prod
          (gaussianReal 0 ((j β + 1 : ℝ) * κ).toNNReal)) β)
    have hc := meas_ge_le_variance_div_sq (memLp_id_gaussianReal' (μ := 0)
      (v := ((j β + 1 : ℝ) * κ).toNNReal) 2 (by norm_num)) hR
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (w019505 _ hκ).le] at hc
    rw [measureReal_def, show {ω : v080436 B | R ≤ (ω β).2} = (fun ω : v080436 B => (ω β).2) ⁻¹' Set.Ici R
      from rfl, hp.measure_preimage measurableSet_Ici.nullMeasurableSet]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun x hx => ?_).trans hc)
    simp only [id, integral_id_gaussianReal, sub_zero, Set.mem_setOf_eq]
    exact le_trans hx (le_abs_self x)
  rw [show {ω : v080436 B | ∃ β, R ≤ (ω β).2} = ⋃ β, {ω | R ≤ (ω β).2} by ext; simp, Finset.sum_mul,
    Finset.sum_div]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun β _ => hb β)

end w357961.w560388.w779380.w114978
