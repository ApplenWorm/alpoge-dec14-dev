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
theorem w284939 : Measurable (v068534 p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem w878980 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : v068534 p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold v068534
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : w354910 (p := p)) (x : ℝ) : ℝ := γ.1 (v068534 p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : v287062 a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (v068534 p)
theorem w081002 (γ γ' : w354910 (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map w284939.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem w844970 [IsAlgClosed K] (hM : M.v296260 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).w775541 := by
  have a₁ : w668408 S.n fun _ => 1 := .const zero_le_one
  refine w775541.v804236 hM (S.J.w918263 (a₁.v371112 hA) (a₁.v371112 hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.w368210
  rw [S.J.w530770 (a₁.v371112 hA) (a₁.v371112 hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem w589181 (γ : w354910 (p := p)) : w668408 S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .v350086 ((γ.2.1.comp w284939).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (v068534 p x) : ℝ) ≤ C := hC ⟨_, w878980 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem w689654 [IsAlgClosed K] (hM : M.v296260 = 1) (I : Set ℝ) (γ : w354910 (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).w775541 := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : w668408 S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (v068534 p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp w284939) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have w158012 := (a₁.v371112 hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine w775541.v078602 hM (S.J.w918263 (a₁.v371112 hA) w158012 (S.w589181 h₁ h₂ γ) ?_) ?_ (S.w844970 hM hA)
    (((S.w844970 hM hB).w676281 hM (-1)).congr hM
      (w136838 (S.J.w315389 _ (a₁.v371112 hB) w158012 (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases w254762 : x ∈ T
    · have hw : (γ.1 (v068534 p x) : ℝ) = v068534 p x := by
        have hI : v068534 p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (v068534 p x) ≠ 0 from w254762)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (w878980 h₁ h₂ hx).1)]
      rw [pull, hw, v068534]
      by_cases hxp : x < p
      · simp [w254762, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, w254762, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (v068534 p x) = 0 := not_not.1 w254762
      simp [pull, w254762, h0]
  · rw [S.J.w530770 (a₁.v371112 hA) w158012]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem w748276 [IsAlgClosed K] (hM : M.v296260 = 1) : Nonempty (w882689 X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.w122668 hlo
  have hγ := S.w589181 h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.v154376 hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            w740982 := fun γ => S.J.I (pull γ)
            add := fun γ γ' w570956 h => S.J.w918263 (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.w315389 c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            w360990 := fun γ γ' => (S.J.w530770 (hγ _) (hγ _)).trans (S.w081002 γ γ')
            one := w104452 (S.J.v048702 hz (hγ _) (.of_forall fun x => by simp [pull, w354910.const])) (S.w336797 hlo)
            w190132 := S.w689654 h₁ h₂ hM }⟩
  rw [m, Measure.map_apply w284939 measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => w878980 h₁ h₂ hx)
end Spec

end w357961.w080701.w631581
