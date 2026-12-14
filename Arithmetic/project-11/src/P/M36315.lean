module

public import P.M47483
import P.M78503

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

namespace w326873
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {hM : M.v296260 = 1} (L : w326873 M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem w380676 (s : K) (ξ : w560912 L.S) (a : ℝ) : (L.w649606 s ξ).step a = L.ev s (ξ.step a) := rfl

theorem w473201 (s : K) (x : M.F) : L.w649606 s (L.w291354 x) = x :=
  w560912.ext (funext fun a => L.w688575 s (x.step a))

theorem w293956 (x : M.F) : L.w991640 (L.w291354 x) = 0 :=
  (lintegral_congr fun a => L.w537502 (x.step a)).trans lintegral_zero

private theorem w497068 (s : K) : L.w649606 s 0 = 0 := by
  ext a
  rw [w380676, w560912.w767154, w560912.w767154, apply_ite (L.ev s), L.w450188, L.w976351]

private theorem w530350 : L.w991640 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [w560912.w767154, apply_ite L.dg, L.w921517.top, L.w921517.bot, ite_self]

theorem w587058 (s : K) (c : ℝ≥0) (ξ : w560912 L.S) : L.w649606 s (c • ξ) = c • L.w649606 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', w497068]
  · ext a
    rw [w380676, w560912.w927538 hc, w560912.w927538 hc, w380676]

theorem w873261 (s : K) (c : ℝ) (ξ : w560912 L.S) : L.w649606 s (ξ.v933416 c) = (L.w649606 s ξ).v933416 c := rfl

theorem w650982 (s : K) (ξ : w560912 L.S) : w225675 (L.w649606 s ξ) = w225675 ξ := (w560912.w023146 _ _ _ ξ ξ).2

private theorem w425603 (s : K) (ξ ζ : w560912 L.S) : w530770 ξ ζ ≤ w530770 (L.w649606 s ξ) (L.w649606 s ζ) :=
  (w560912.w023146 _ _ _ ξ ζ).1

theorem w536773 (s : K) (ξ ζ : w560912 L.S) : dist (L.w649606 s ξ) (L.w649606 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, v758105, v758105, w650982, w650982]
  linarith [L.w425603 s ξ ζ]

theorem w380536 (s : K) {ξ : w560912 L.S} : w032032 (L.w649606 s ξ) R ↔ w032032 ξ R := by
  refine ⟨fun h => ⟨w694147.w232318 ?_, fun a ha => w694147.w510855 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [v296260, ← L.w415611 s, ← L.w415611 s, ← w380676, h.1, L.w450188]
  · rw [← L.w415611 s, ← w380676, h.2 a ha, w694147.val_bot]
  · rw [w380676, h.1, L.w450188]
  · rw [w380676, h.2 a ha, L.w976351]

theorem w094596 (c : ℝ≥0) (ξ : w560912 L.S) : L.w991640 (c • ξ) = c * L.w991640 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', w530350, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.w921517.w307784 ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [w991640, w560912.w927538 hc, div_eq_mul_inv, h]

theorem w343406 (c : ℝ) (ξ : w560912 L.S) : L.w991640 (ξ.v933416 c) = L.w991640 ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem w493800 {ξ ζ : w560912 L.S} (hξ : w032032 ξ R) (hζ : w032032 ζ R) : L.w991640 (ξ ⊞₂ ζ) ≤ L.w991640 ξ + L.w991640 ζ :=
  L.w921517.w430105 L.w263693 hξ hζ

private theorem w263495 {ξ : w560912 L.S} (hR : 0 ≤ R) (hξ : w032032 ξ R) (h₁ : L.w991640 ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (w530770 (w560912.v777704 (L.ev s y)) (L.w649606 s ξ) - w530770 (w560912.v777704 y) ξ) ≤
      (L.w991640 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.w630835 s (ξ.step a) y) volume (-R) R := fun s =>
    (w478786 (L.w649606 s ξ) (L.ev s y) _ _).sub (w478786 ξ y _ _)
  have w721853 : ∀ s, w530770 (w560912.v777704 (L.ev s y)) (L.w649606 s ξ) - w530770 (w560912.v777704 y) ξ = ∫ a in -R..R, L.w630835 s (ξ.step a) y := by
    intro s
    rw [w044525, w044525 _ ξ, ((L.w380536 s).2 hξ).w649972 hR, hξ.w649972 hR, L.w415611, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (w478786 _ _ _ _)
        (w478786 _ _ _ _)]
    rfl
  have hD := (w212900 h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((w847846 h₁).mono fun a ha => by
      have := w285251 ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    w262748 hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [w721853]
  linarith

theorem w235332 {ξ ζ : w560912 L.S} (hR : 0 ≤ R) (hξ : w032032 ξ R) (hζ : w032032 ζ R) (h₁ : L.w991640 ξ ≠ ∞)
    (h₂ : L.w991640 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ) ≤ 2 * R * ((L.w991640 ξ).toReal + (L.w991640 ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => w530770 (w560912.v777704 (L.ev s (ξ.step a))) (L.w649606 s ζ) -
      w530770 (w560912.v777704 (ξ.step a)) ζ) volume (-R) R := fun s =>
    (w560912.w864124 (L.w649606 s ξ) _ _ _).sub (w560912.w864124 ξ _ _ _)
  have w721853 : ∀ s, w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ =
      ∫ a in -R..R, (w530770 (w560912.v777704 (L.ev s (ξ.step a))) (L.w649606 s ζ) - w530770 (w560912.v777704 (ξ.step a)) ζ) := by
    intro s
    have hs := (L.w380536 s).2 hξ
    rw [w560912.w727992 hR hs.1 hs.2, w560912.w727992 hR hξ.1 hξ.2, w649606, w649606, w560912.w274516, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (w560912.w864124 _ _ _ _)
        (w560912.w864124 _ _ _ _)]
    rfl
  have hD := ((w212900 h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.w991640 ζ).toReal)).add hD)
    (ae_restrict_of_ae ((w847846 h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.w263495 hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, w262748 hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [w721853]
  linarith

theorem w974801 {ξ ζ : w560912 L.S} (hν : v234420 ν π) (hR : 0 ≤ R) (hξ : w032032 ξ R) (hζ : w032032 ζ R)
    (h₁ : L.w991640 ξ ≠ ∞) (h₂ : L.w991640 ζ ≠ ∞) :
    (𝔼 i, (w530770 (L.w649606 (ν i) ξ) (L.w649606 (ν i) ζ) - w530770 ξ ζ)) ≤
      π * (2 * R * ((L.w991640 ξ).toReal + (L.w991640 ζ).toReal)) :=
  hν.v504601 (f := fun s => w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ) (fun s => sub_nonneg.2 (L.w425603 s ξ ζ))
    (L.w235332 hR hξ hζ h₁ h₂)

theorem w202303 (s : K) (ξ ζ : w560912 L.S) : dist (L.w649606 s (ξ ⊞₂ ζ)) (L.w649606 s ξ ⊞₂ L.w649606 s ζ) ^ 2 ≤
    2 * (w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ) := by
  have w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := v767560.w773463 ξ ζ ξ w755921
  have h₂ := v767560.w773463 ξ ζ ζ w755921
  have cn := v767560.w773463 (L.w649606 s ξ) (L.w649606 s ζ) (L.w649606 s (v767560.mid ξ ζ)) w755921
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.w536773 s (v767560.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.w536773 s (v767560.mid ξ ζ) ζ) 2
  have e₁ := v758105 ξ ζ
  have e₂ := v758105 (L.w649606 s ξ) (L.w649606 s ζ)
  rw [w650982, w650982] at e₂
  rw [dist_self, dist_comm ξ (v767560.w281695 _ _ _), ← v767560.mid] at h₁
  rw [dist_self, dist_comm ζ (v767560.w281695 _ _ _), dist_comm ζ ξ, ← v767560.mid] at h₂
  rw [← v767560.mid] at cn
  rw [box, box, w587058, w889043, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem w138128 (z : ι → M.F) (ξ : w560912 L.S) :
    L.w707904 ν ϑ z ξ = (𝔼 i, w225675 (z i) ^ 2) / 2 - L.w357619 ν ϑ z ξ + w225675 ξ ^ 2 / 2 := by
  simp only [w707904, w357619, v758105, w650982, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem v863511 {z : ι → M.F} {ξ : w560912 L.S} : L.v210510 ν ϑ z ξ ↔ L.w991640 ξ ≠ ∞ ∧
    ∀ ζ, L.w991640 ζ ≠ ∞ → L.w357619 ν ϑ z ζ - w530770 ζ ξ ≤ L.w357619 ν ϑ z ξ - w225675 ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [w138128, w138128, v758105]
  constructor <;> intro h <;> linarith

private theorem w259590 {L : Type*} [w694147 L] (x : w560912 L) : w530770 (w560912.v777704 ⊤) x = x.v463997 := by
  have e : (w560912.v777704 ⊤ : w560912 L) = w560912.const 1 := by
    ext a
    rw [w560912.w340612, w560912.w683294]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, w560912.w120078, one_mul]

private theorem w186099 (s : K) (ξ : w560912 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => w530770 (w560912.v777704 (L.ev s (ξ.step c))) y) volume a b :=
  w560912.w864124 (L.w649606 s ξ) y a b

omit [Nonempty ι] in
private theorem w460238 (z : ι → M.F) (ξ : w560912 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.w501155 ν z (ξ.step c)) volume a b := by
  simp only [w501155, Fintype.expect_eq_sum_div_card, w044525 (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.w186099 (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem w394409 (z : ι → M.F) {ξ : w560912 L.S} (hR : 0 ≤ R) (hξ : w032032 ξ R) (h : L.w991640 ξ ≠ ∞) :
    L.w357619 ν ϑ z ξ = -R * L.w501155 ν z ⊤ + ∫ a in -R..R, (L.w501155 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have w721853 : ∀ i, w530770 (z i) (L.w649606 (ν i) ξ) =
      -R * w530770 (z i) (w560912.v777704 ⊤) + ∫ a in -R..R, w530770 (w560912.v777704 (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.w380536 (ν i)).2 hξ
    rw [w044525, w560912.w727992 hR hs.1 hs.2, w044525 (z i), w259590]
    rfl
  rw [intervalIntegral.integral_sub (L.w460238 z ξ _ _)
    ((w212900 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    w262748 hξ h, w357619, ← add_sub_assoc]
  simp only [w721853, w501155, L.w450188, Finset.expect_add_distrib, ← Finset.mul_expect, w044525 (z _) (w560912.v777704 (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.w186099 (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem w790878 (w370961 : 0 ≤ ϑ) {z : ι → M.F} {h : w560912 L.S}
    (H : ∀ (ζ : w560912 L.S) (A : ℝ≥0), w032032 ζ A → L.w991640 ζ ≠ ∞ → L.w357619 ν ϑ z ζ ≤ w530770 h ζ) {ζ : w560912 L.S}
    (hζ : L.w991640 ζ ≠ ∞) : L.w357619 ν ϑ z ζ ≤ w530770 h ζ := by
  have ev : ∀ s, Continuous (L.w649606 s) := fun s =>
    (LipschitzWith.mk_one (L.w536773 s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, w530770 (z i) (L.w649606 (ν i) ξ)) - ϑ * (L.w991640 ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (w862150 _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (w805022 ζ))
    (((w862150 h).tendsto ζ).comp (w805022 ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (w032032.v311397 n ζ) (ne_top_of_le_ne_top hζ (w422931 n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (w422931 n ζ)) w370961) _

theorem v413367 (hν : v234420 ν π) (w370961 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, w032032 (z i) R) : ∃ ξ, L.v210510 ν ϑ z ξ ∧ w032032 ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.w974967 hν w370961 hR hπ hz
  have top : L.w501155 ν z ⊤ = h.v463997 := by
    have e := (heq (-R)).2
    rwa [hh.1, L.w921517.top, ENNReal.toReal_zero, mul_zero, sub_zero, w259590] at e
  have fin : L.w991640 h ≠ ∞ := by
    refine w317690 hh (fun a => (heq a).1) ?_
    have int := ((L.w460238 (ν := ν) z h (-R) R).sub
      (w560912.w864124 h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ w370961.ne'] using int
  have self : L.w357619 ν ϑ z h = w225675 h ^ 2 := by
    simp only [L.w394409 z hR hh fin, ← w206583, w560912.w727992 hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.v863511.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, w044525]
  refine L.w790878 w370961.le (fun ζ A hA hζ => ?_) hζ
  rw [L.w394409 z A.coe_nonneg hA hζ, w044525, w560912.w727992 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.w460238 z ζ _ _).sub ((w212900 hζ).intervalIntegrable.const_mul ϑ))
    (w560912.w864124 ζ h _ _) ?_)
  exact ae_restrict_of_ae ((w847846 hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ w005195 : w560912 L.S}

theorem v210510.w304582 (h : L.v210510 ν ϑ z ξ) : L.w357619 ν ϑ z ξ = w225675 ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.v863511.1 h
  have h₀ := h 0 (by rw [w530350]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [w094596]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.w357619 ν ϑ z 0 = 0 := by simp [w357619, w497068, w530350, w087532]
  have e₂ : L.w357619 ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.w357619 ν ϑ z ξ := by
    simp only [w357619, w587058, w094596, w659468, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, w468558] at h₀
  rw [e₂, w126598, w206583, NNReal.coe_ofNat] at h₂
  linarith

theorem v210510.w812521 (h : L.v210510 ν ϑ z ξ) {ζ : w560912 L.S} (hζ : L.w991640 ζ ≠ ∞) : L.w357619 ν ϑ z ζ ≤ w530770 ζ ξ := by
  linarith [(L.v863511.1 h).2 ζ hζ, h.w304582]

theorem v210510.w094141 (h : L.v210510 ν ϑ z ξ) : L.w707904 ν ϑ z ξ ≤ (𝔼 i, w225675 (z i) ^ 2) / 2 := by
  rw [w138128, h.w304582]
  linarith [sq_nonneg (w225675 ξ)]

theorem v210510.w994276 (h : L.v210510 ν ϑ z ξ) (h' : L.v210510 ν ϑ z' w005195) : dist ξ w005195 ≤ 𝔼 i, dist (z i) (z' i) := by
  have w098123 : (𝔼 i, (w530770 (z i) (L.w649606 (ν i) ξ) - w530770 (z' i) (L.w649606 (ν i) ξ) - w530770 (z i) (L.w649606 (ν i) w005195) +
      w530770 (z' i) (L.w649606 (ν i) w005195))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ w005195 :=
    Finset.expect_le_expect fun i _ =>
      (w097848 _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.w536773 _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at w098123
  have h₁ := h.w812521 h'.1
  have h₂ := h'.w812521 h.1
  have h₃ := h.w304582
  have h₄ := h'.w304582
  have sq : dist ξ w005195 * dist ξ w005195 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ w005195 := by
    rw [← sq, v758105]
    rw [w044525] at h₁
    simp only [w357619] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := w005195)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem w265018 (φ : M.tov747052.Hom M.tov747052) (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M) (φ.app Unit A) = w322504.w553964 A)
    (x y : M.F) : dist (w322504.w842033 φ hφ x) (w322504.w842033 φ hφ y) = dist x y :=
  w560912.w269363 _ _ _ (map_inf (φ.app Unit)) x y

private theorem v396411 (L : w326873 M hM) (φ : M.tov747052.Hom M.tov747052)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ.app ι A) = w322504.w553964 A) :
    ∃ Ψ : w560912 L.S → w560912 L.S, Isometry Ψ ∧ (∀ ζ s, L.w649606 s (Ψ ζ) = w322504.w842033 φ (hφ Unit) (L.w649606 s ζ)) ∧
      (∀ ζ, L.w991640 (Ψ ζ) ≤ L.w991640 ζ) ∧ ∀ ζ R, w032032 ζ R → w032032 (Ψ ζ) R := by
  obtain ⟨ψ, w573381, w000881, w375690⟩ := L.push φ hφ
  refine ⟨w560912.v470658 (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) w573381 ψ.map_top',
    Isometry.of_dist_eq (w560912.w269363 _ _ _ (map_inf ψ)), fun ζ s => w560912.ext (funext fun a => w000881 s _),
    fun ζ => lintegral_mono fun a => w375690 _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [w560912.w040377, h.1]; exact ψ.map_top'
  · rw [w560912.w040377, h.2 a ha]; exact ψ.map_bot'

theorem w577225 (L : w326873 M hM) (φ φ' : M.tov747052.Hom M.tov747052)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ.app ι A) = w322504.w553964 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ'.app ι A) = w322504.w553964 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : w560912 L.S → w560912 L.S, Isometry Ψ ∧ (∀ ζ s, L.w649606 s (Ψ ζ) = w322504.w842033 φ (hφ Unit) (L.w649606 s ζ)) ∧
      (∀ ζ, L.w991640 (Ψ ζ) ≤ L.w991640 ζ) ∧ (∀ ζ R, w032032 ζ R → w032032 (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : w560912 L.S), 0 ≤ ϑ →
        L.v210510 ν ϑ z ζ → L.v210510 ν ϑ (fun i => w322504.w842033 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.v396411 φ hφ
  obtain ⟨w306442, -, w521630, w102650, -⟩ := L.v396411 φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' w370961 h h' => ?_⟩
  have back : ∀ x, w322504.w842033 φ' (hφ' Unit) (w322504.w842033 φ (hφ Unit) x) = x := fun x =>
    w560912.ext (funext fun a => inv _)
  have h₁ : L.w707904 ν ϑ (fun i => w322504.w842033 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.w707904 ν ϑ z ζ := by
    simp only [w707904, ev, w265018]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.w707904 ν ϑ z (w306442 ζ') ≤ L.w707904 ν ϑ (fun i => w322504.w842033 φ (hφ Unit) (z i)) ζ' := by
    simp only [w707904, w521630, ← w265018 φ' (hφ' Unit) (w322504.w842033 φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, w102650 ζ']
  have h₃ := h.2 (w306442 ζ') (ne_top_of_le_ne_top h'.1 (w102650 ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (w306442 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end w326873

end w357961.w080701
