import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631
import P.M64632
import P.M23078
import P.M47694

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w177052 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma w284401 {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma v465727 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (w284401 T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma w095544 : volume (w068149 K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma v087576 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (w252402 A y * w745677 A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [w252402, w745677]
  · obtain ⟨v, w573381⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [w745677, hA, ite_false]
    rw [Finset.prod_eq_zero w573381 (by simp)]
    simp

private lemma w789663 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (w252402 A y * w745677 A a (fun v ↦ t * w894021 y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ w984611 y v := w775379
  unfold w252402 w745677 w894021
  fun_prop

open scoped Classical in
theorem w666121 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in w068149 K,
      ‖w b * (w252402 A y * w745677 A (b : K) (fun v ↦ t * w894021 y v))‖ₑ ≠ ⊤) :
    w376062 (S : Set K) w A t - w004386 K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in w068149 K,
        w b * (w252402 A y * w745677 A (b : K) (fun v ↦ t * w894021 y v)) := by
  have := w177052 (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (w252402 A y * w745677 A a (fun v ↦ t * w894021 y v)) with hF
  set μ := volume.restrict (w068149 K) with hμ
  have w753407 : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : w376062 (S : Set K) w A t = ∫ y in w068149 K, ∑' a : (S : Set K), F a y := by
    unfold w376062
    congr 1
    funext y
    rw [w782510, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, w252402]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ v087576 w A y _
  have w262360 : ∫⁻ y in w068149 K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (w095544 (K := K)).ne)
  have w109900 : ∑' a : (S : Set K), ∫⁻ y in w068149 K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [v465727 (S : Set K) w753407 (fun a ↦ ∫⁻ y in w068149 K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨w262360, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (w789663 w A t a).aestronglyMeasurable) w109900]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in w068149 K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal w109900) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top w109900 (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in w068149 K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in w068149 K, F 0 y = w004386 K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, w004386]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [v465727 (S : Set K) w753407 (fun a ↦ ∫ y in w068149 K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end w838313

end v648205
