module
public import Mathlib
public import P.M04735
import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w154282
open w357961 w357961.w080701

def w989057 (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem w989057.add (hf : w989057 f) (hg : w989057 g) : w989057 (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem w989057.v121055 (hf : w989057 f) (hg : w989057 g) : w989057 (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem w989057.mul (hf : w989057 f) (hg : w989057 g) : w989057 (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem w989057.v305283 (hf : w989057 f) (c : ℝ) : w989057 (fun μ => c * f μ) :=
  w989057.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem w989057.v078602 {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, w989057 (F i)) :
    w989057 (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : w989057 (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : w989057 (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem w989057.v425929 {p : ℕ} [Fact p.Prime] (hf : w989057 f) : Integrable f (w099946 p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem w398351 {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ w357961.w560388.v383305 p, γ μ ≤ B) :
    w989057 (fun μ => (w883580.v036057 p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [w883580.v036057]
  by_cases h : μ ∈ w357961.w560388.v383305 p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem w966547 {p : ℕ} [Fact p.Prime] (hf : w989057 f) (hg : w989057 g) :
    (∫ μ, f μ ∂w099946 p) + ∫ μ, g μ ∂w099946 p = ∫ μ, f μ + g μ ∂w099946 p :=
  (integral_add hf.v425929 hg.v425929).symm

theorem w146599 {p : ℕ} [Fact p.Prime] (hf : w989057 f) (hg : w989057 g) :
    (∫ μ, f μ ∂w099946 p) - ∫ μ, g μ ∂w099946 p = ∫ μ, f μ - g μ ∂w099946 p :=
  (integral_sub hf.v425929 hg.v425929).symm

theorem v817523 (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂w099946 p = ∫ μ, c * f μ ∂w099946 p :=
  (integral_const_mul c f).symm

theorem w578471 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, w989057 (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂w099946 p = ∫ μ, ∑ i ∈ s, F i μ ∂w099946 p :=
  (integral_finset_sum s fun i hi => (h i hi).v425929).symm

end w883580.w154282
