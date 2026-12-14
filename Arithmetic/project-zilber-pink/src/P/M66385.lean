module

public import P.M87664
public import P.M44995

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w631581
open w903466 v767560 v287062 w778370
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

def v068534 (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem w284939 : Measurable (v068534 p) := by
  unfold v068534
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem w878980 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    v068534 p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold v068534
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : w354910 (p := p)) (x : ℝ) : ℝ := γ.1 (v068534 p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : v287062 a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (v068534 p)
theorem w081002 (γ γ' : w354910 (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map w284939.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem w844970 [IsAlgClosed K] (hM : M.v296260 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).w775541 := by
  have h1 : w668408 S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine w775541.v804236 hM (S.J.w918263 (h1.v371112 hA) (h1.v371112 hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.w368210
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.w530770 (h1.v371112 hA) (h1.v371112 hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem w589181 (γ : w354910 (p := p)) : w668408 S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .v350086 ((γ.2.1.comp w284939).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (v068534 p x) ≤ B := hB ⟨_, w878980 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem w689654 [IsAlgClosed K] (hM : M.v296260 = 1) (I : Set ℝ) (γ : w354910 (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).w775541 := by
  set G := v068534 p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := w284939 (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : w668408 S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.v371112 (hG.inter hP)
  have hB := h1.v371112 (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.w844970 hM (hG.inter hP)
  refine w775541.v078602 hM (S.J.w918263 hA hB' (S.w589181 h₁ h₂ γ) ?_) ?_ hX
    (w775541.congr hM ((S.w844970 hM (hG.diff hP)).w676281 hM (-1))
      (w136838 (S.J.w315389 c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := w878980 h₁ h₂ hx
    have hw0 : 0 < v068534 p x := by linarith [hw.1]
    have e : v068534 p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : v068534 p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.w530770 hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem w748276 [IsAlgClosed K] (hM : M.v296260 = 1) : Nonempty (w882689 X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.w122668 hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.v154376 hi).2
  have hadm := S.w589181 h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply w284939 measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => w878980 h₁ h₂ hx))
    w740982 := fun γ => S.J.I (pull γ)
    add := fun γ γ' w570956 h => S.J.w918263 (hadm γ) (hadm γ') (hadm w570956)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.w315389 c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    w360990 := fun γ γ' => (S.J.w530770 (hadm γ) (hadm γ')).trans (S.w081002 γ γ')
    one := w104452 (S.J.v048702 (S.w122668 hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, w354910.const])) (S.w336797 hlo)
    w190132 := fun I γ h => S.w689654 h₁ h₂ hM I γ h }⟩

end Spec

end w357961.w080701.w631581
