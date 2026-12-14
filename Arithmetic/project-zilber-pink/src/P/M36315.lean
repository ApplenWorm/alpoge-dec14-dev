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

private theorem w380676 (s : K) (ξ : w560912 L.S) (a : ℝ) :
    (L.w649606 s ξ).step a = L.ev s (ξ.step a) := rfl
theorem w473201 (s : K) (x : M.F) : L.w649606 s (L.w291354 x) = x := by
  exact w560912.ext (funext fun a => L.w688575 s _)
theorem w293956 (x : M.F) : L.w991640 (L.w291354 x) = 0 := by
  simp [w991640, w291354, L.w537502]
private theorem w497068 (s : K) : L.w649606 s 0 = 0 := by
  exact w560912.w200962 _ _ _
private theorem w530350 : L.w991640 0 = 0 := by
  simp [w991640, w560912.w767154, apply_ite L.dg, L.w921517.top, L.w921517.bot]
theorem w587058 (s : K) (c : ℝ≥0) (ξ : w560912 L.S) : L.w649606 s (c • ξ) = c • L.w649606 s ξ := by
  exact w560912.w903514 _ _ _ c ξ
theorem w873261 (s : K) (c : ℝ) (ξ : w560912 L.S) :
    L.w649606 s (ξ.v933416 c) = (L.w649606 s ξ).v933416 c := rfl
theorem w650982 (s : K) (ξ : w560912 L.S) : w225675 (L.w649606 s ξ) = w225675 ξ := by
  exact (w560912.w023146 _ _ _ ξ ξ).2
private theorem w425603 (s : K) (ξ ζ : w560912 L.S) : w530770 ξ ζ ≤ w530770 (L.w649606 s ξ) (L.w649606 s ζ) := by
  exact (w560912.w023146 _ _ _ ξ ζ).1
theorem w536773 (s : K) (ξ ζ : w560912 L.S) : dist (L.w649606 s ξ) (L.w649606 s ζ) ≤ dist ξ ζ := by
  have h := (w560912.w670827 (L.ev s) (L.w415611 s) (L.w450188 s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem w380536 (s : K) {ξ : w560912 L.S} : w032032 (L.w649606 s ξ) R ↔ w032032 ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => w694147.w614521 (by
      rw [← L.w415611 s x, h, L.w263693, ← hM]; exact le_rfl),
      fun h => h ▸ L.w450188 s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => w694147.w974805 (le_of_eq (by rw [← L.w415611 s x, h, w694147.val_bot])),
      fun h => h ▸ L.w976351 s⟩
  simp only [w032032, w649606, w560912.w040377, top, bot]
theorem w094596 (c : ℝ≥0) (ξ : w560912 L.S) : L.w991640 (c • ξ) = c * L.w991640 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [w903466.zero_smul', w530350, ENNReal.coe_zero, zero_mul]
  · simp only [w991640, w560912.w927538 hc, div_eq_inv_mul]
    rw [← lintegral_map (L.w921517.w307784 ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem w343406 (c : ℝ) (ξ : w560912 L.S) : L.w991640 (ξ.v933416 c) = L.w991640 ξ := by
  simp only [w991640, w560912.w328518]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem w493800 {ξ ζ : w560912 L.S} (hξ : w032032 ξ R) (hζ : w032032 ζ R) :
    L.w991640 (ξ ⊞₂ ζ) ≤ L.w991640 ξ + L.w991640 ζ := by
  exact L.w921517.w430105 L.w263693 hξ hζ
private theorem w263495 {ξ : w560912 L.S} (hR : 0 ≤ R) (hξ : w032032 ξ R) (h₁ : L.w991640 ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (w530770 (w560912.v777704 (L.ev s y)) (L.w649606 s ξ) - w530770 (w560912.v777704 y) ξ) ≤
      (L.w991640 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, w530770 (w560912.v777704 (L.ev s y)) (L.w649606 s ξ) - w530770 (w560912.v777704 y) ξ =
      ∫ a in -R..R, L.w630835 s (ξ.step a) y := by
    intro s _
    rw [w903466.w044525 (w560912.v777704 (L.ev s y)), w903466.w044525 (w560912.v777704 y),
      ((L.w380536 s).2 hξ).w649972 hR, hξ.w649972 hR, L.w415611, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (w478786 (L.w649606 s ξ) (L.ev s y) _ _)
        (w478786 ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.w630835 s (ξ.step a) y) volume (-R) R :=
    fun s _ => (w478786 (L.w649606 s ξ) (L.ev s y) _ _).sub
      (w478786 ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.w630835 s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((w212900 h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [w847846 h₁] with a ha
        have := w285251 ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (w212900 h₁).intervalIntegrable
        intervalIntegrable_const, w262748 hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem w235332 {ξ ζ : w560912 L.S} (hR : 0 ≤ R) (hξ : w032032 ξ R) (hζ : w032032 ζ R)
    (h₁ : L.w991640 ξ ≠ ∞)
    (h₂ : L.w991640 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ) ≤
      2 * R * ((L.w991640 ξ).toReal + (L.w991640 ζ).toReal) := by
  have e : ∀ s ∈ T, w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ = ∫ a in -R..R,
      (w530770 (w560912.v777704 ((L.w649606 s ξ).step a)) (L.w649606 s ζ) - w530770 (w560912.v777704 (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.w380536 s).2 hξ
    rw [w560912.w727992 hR hs.1 hs.2, w560912.w727992 hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (w560912.w864124 _ _ _ _)
        (w560912.w864124 ξ ζ _ _),
      show (L.w649606 s ζ).v463997 = ζ.v463997 from w560912.w274516 _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => w530770 (w560912.v777704 ((L.w649606 s ξ).step a)) (L.w649606 s ζ) -
      w530770 (w560912.v777704 (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (w560912.w864124 _ _ _ _).sub (w560912.w864124 _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    w530770 (w560912.v777704 ((L.w649606 s ξ).step a)) (L.w649606 s ζ) - w530770 (w560912.v777704 (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.w991640 ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((w212900 h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [w847846 h₁] with a ha using L.w263495 hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((w212900 h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, w262748 hξ h₁, smul_eq_mul]
      ring
theorem w974801 {ξ ζ : w560912 L.S} (hν : v234420 ν π) (hR : 0 ≤ R) (hξ : w032032 ξ R)
    (hζ : w032032 ζ R)
    (h₁ : L.w991640 ξ ≠ ∞) (h₂ : L.w991640 ζ ≠ ∞) :
    (𝔼 i, (w530770 (L.w649606 (ν i) ξ) (L.w649606 (ν i) ζ) - w530770 ξ ζ)) ≤
      π * (2 * R * ((L.w991640 ξ).toReal + (L.w991640 ζ).toReal)) := by
  exact hν.v504601 (f := fun s => w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ)
    (fun s => sub_nonneg.2 (L.w425603 s ξ ζ)) fun T => L.w235332 hR hξ hζ h₁ h₂ T
theorem w202303 (s : K) (ξ ζ : w560912 L.S) : dist (L.w649606 s (ξ ⊞₂ ζ)) (L.w649606 s ξ ⊞₂ L.w649606 s ζ) ^ 2 ≤
    2 * (w530770 (L.w649606 s ξ) (L.w649606 s ζ) - w530770 ξ ζ) := by
  have h1 := w903466.w828581 (L.w649606 s (ξ ⊞₂ ζ)) (L.w649606 s ξ) (L.w649606 s ζ)
  have h2 := L.w425603 s (ξ ⊞₂ ζ) ξ
  have h3 := L.w425603 s (ξ ⊞₂ ζ) ζ
  have h4 := w903466.w828581 ξ ξ ζ
  have h5 := w903466.w828581 ζ ξ ζ
  rw [w903466.w044525 (ξ ⊞₂ ζ)] at h2 h3
  rw [w903466.w206583] at h4 h5
  rw [w903466.w044525 ζ ξ] at h5
  rw [w903466.v758105, L.w650982, w903466.w909958, w903466.w909958, L.w650982, L.w650982]
  linarith

private theorem w138128 (z : ι → M.F) (ξ : w560912 L.S) :
    L.w707904 ν ϑ z ξ = (𝔼 i, w225675 (z i) ^ 2) / 2 - L.w357619 ν ϑ z ξ + w225675 ξ ^ 2 / 2 := by
  simp only [w707904, w357619, w903466.v758105, w650982, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem v863511 {z : ι → M.F} {ξ : w560912 L.S} : L.v210510 ν ϑ z ξ ↔ L.w991640 ξ ≠ ∞ ∧
    ∀ ζ, L.w991640 ζ ≠ ∞ → L.w357619 ν ϑ z ζ - w530770 ζ ξ ≤ L.w357619 ν ϑ z ξ - w225675 ξ ^ 2 := by
  simp only [v210510, w138128, w903466.v758105]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem w259590 {L : Type*} [w694147 L] (x : w560912 L) : w530770 (w560912.v777704 ⊤) x = x.v463997 := by
  rw [w560912.w226703, w560912.w120078, one_mul]
private theorem w186099 (s : K) (ξ : w560912 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => w530770 y (w560912.v777704 (L.ev s (ξ.step c)))) volume a b := by
  simp only [w903466.w044525 y]
  exact w560912.w864124 (L.w649606 s ξ) y a b
omit [Nonempty ι] in
private theorem w460238 (z : ι → M.F) (ξ : w560912 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.w501155 ν z (ξ.step c)) volume a b := by
  simp only [w501155, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.w186099 (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.w186099 (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem w394409 (z : ι → M.F) {ξ : w560912 L.S} (hR : 0 ≤ R) (hξ : w032032 ξ R)
    (h : L.w991640 ξ ≠ ∞) : L.w357619 ν ϑ z ξ = -R * L.w501155 ν z ⊤ +
      ∫ a in -R..R, (L.w501155 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, w530770 (z i) (L.w649606 (ν i) ξ) = -R * w530770 (z i) (w560912.v777704 (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, w530770 (z i) (w560912.v777704 (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.w380536 (ν i)).2 hξ
    rw [w903466.w044525 (z i) (L.w649606 (ν i) ξ), w560912.w727992 hR hi.1 hi.2, L.w450188,
      w903466.w044525 (z i) (w560912.v777704 ⊤), w259590]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => w903466.w044525 _ _
  have w833458 : ∫ a in -R..R, L.w501155 ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, w530770 (z i) (w560912.v777704 (L.ev (ν i) (ξ.step a))) := by
    simp only [w501155, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.w186099 (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.w460238 z ξ _ _)
      ((w212900 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    w262748 hξ h, w833458]
  simp only [w357619, w501155, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem w790878 (w370961 : 0 ≤ ϑ) {z : ι → M.F} {h : w560912 L.S}
    (H : ∀ (ζ : w560912 L.S) (A : ℝ≥0), w032032 ζ A → L.w991640 ζ ≠ ∞ → L.w357619 ν ϑ z ζ ≤ w530770 h ζ)
    {ζ : w560912 L.S}
    (hζ : L.w991640 ζ ≠ ∞) : L.w357619 ν ϑ z ζ ≤ w530770 h ζ := by
  have hc : Continuous fun x => (𝔼 i, w530770 (z i) (L.w649606 (ν i) x)) - w530770 h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (w862150 (z i)).comp
      (w560912.w670827 _ _ _).continuous).div_const _).sub (w862150 h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (w560912.w805022 ζ)) fun A =>
    show _ ≤ ϑ * (L.w991640 ζ).toReal by
      have hA := H (ζ.v311397 A) A (w032032.v311397 A ζ) (ne_top_of_le_ne_top hζ (w422931 A ζ))
      simp only [w357619] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (w422931 A ζ)) w370961]
  simp only [w357619]
  linarith
theorem v413367 (hν : v234420 ν π) (w370961 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, w032032 (z i) R) : ∃ ξ, L.v210510 ν ϑ z ξ ∧ w032032 ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.w974967 hν w370961 hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.w460238 z h _ _).sub (w560912.w864124 h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ w370961.ne']
  have hfin : L.w991640 h ≠ ∞ := w317690 hR' (fun a => (heq a).1) hint
  have top : L.w501155 ν z ⊤ = h.v463997 := by
    have := (heq (-R)).2
    rwa [hR'.1, L.w921517.top, ENNReal.toReal_zero, mul_zero, sub_zero, w259590] at this
  have self : L.w357619 ν ϑ z h = w225675 h ^ 2 := by
    rw [L.w394409 z hR hR' hfin, ← w903466.w206583, w560912.w727992 hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.v863511.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, w903466.w044525]
  refine L.w790878 w370961.le (fun ζ A hA hfA => ?_) hζ
  rw [L.w394409 z A.coe_nonneg hA hfA, w903466.w044525,
    w560912.w727992 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.w460238 z ζ _ _).sub
      ((w212900 hfA).intervalIntegrable.const_mul ϑ))
    (w560912.w864124 ζ h _ _) ?_)
  filter_upwards [w847846 hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ w005195 : w560912 L.S}

theorem v210510.w304582 (h : L.v210510 ν ϑ z ξ) : L.w357619 ν ϑ z ξ = w225675 ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.v863511.1 h
  have h0 := H 0 (by simp [w530350])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [w094596, ENNReal.mul_eq_top, hf])
  simp only [w357619, w497068, w587058, w530350, w094596, w903466.w087532, w903466.w468558,
    w903466.w659468, w903466.w126598, w903466.w206583, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem v210510.w812521 (h : L.v210510 ν ϑ z ξ) {ζ : w560912 L.S} (hζ : L.w991640 ζ ≠ ∞) :
    L.w357619 ν ϑ z ζ ≤ w530770 ζ ξ := by
  have H := (L.v863511.1 h).2 ζ hζ
  rw [h.w304582] at H
  linarith
theorem v210510.w094141 (h : L.v210510 ν ϑ z ξ) : L.w707904 ν ϑ z ξ ≤ (𝔼 i, w225675 (z i) ^ 2) / 2 := by
  rw [L.w138128 z ξ, h.w304582]
  linarith [sq_nonneg (w225675 ξ)]
theorem v210510.w994276 (h : L.v210510 ν ϑ z ξ) (h' : L.v210510 ν ϑ z' w005195) :
    dist ξ w005195 ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.w812521 h'.1
  have e2 := h.w304582
  have w694113 := h'.w812521 h.1
  have w033666 := h'.w304582
  simp only [w357619] at e1 e2 w694113 w033666
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (w903466.w097848 (z i) (z' i) (L.w649606 (ν i) ξ) (L.w649606 (ν i) w005195)).trans
      (mul_le_mul_of_nonneg_left (L.w536773 (ν i) ξ w005195) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := w903466.v758105 ξ w005195
  rw [w903466.w044525 w005195 ξ] at e1
  have key : dist ξ w005195 ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ w005195 := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ w005195).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem w265018 (φ : M.tov747052.Hom M.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M) (φ.app Unit A) = w322504.w553964 A)
    (x y : M.F) : dist (w322504.w842033 φ hφ x) (w322504.w842033 φ hφ y) = dist x y := by
  exact (w322504.w483992 φ hφ).dist_eq x y
private theorem v396411 (L : w326873 M hM) (φ : M.tov747052.Hom M.tov747052)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ.app ι A) = w322504.w553964 A) :
    ∃ Ψ : w560912 L.S → w560912 L.S, Isometry Ψ ∧
      (∀ ζ s, L.w649606 s (Ψ ζ) = w322504.w842033 φ (hφ Unit) (L.w649606 s ζ)) ∧
      (∀ ζ, L.w991640 (Ψ ζ) ≤ L.w991640 ζ) ∧ ∀ ζ R, w032032 ζ R → w032032 (Ψ ζ) R := by
  obtain ⟨ψ, w573381, w000881, w375690⟩ := L.push φ hφ
  refine ⟨w560912.v470658 ⟨ψ, OrderHomClass.mono ψ⟩ w573381 (map_top ψ),
    w560912.w371787 _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => w375690 (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact w560912.ext (funext fun a => w000881 s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem w577225 (L : w326873 M hM) (φ φ' : M.tov747052.Hom M.tov747052)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ.app ι A) = w322504.w553964 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := M) (φ'.app ι A) = w322504.w553964 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : w560912 L.S → w560912 L.S, Isometry Ψ ∧
      (∀ ζ s, L.w649606 s (Ψ ζ) = w322504.w842033 φ (hφ Unit) (L.w649606 s ζ)) ∧
      (∀ ζ, L.w991640 (Ψ ζ) ≤ L.w991640 ζ) ∧ (∀ ζ R, w032032 ζ R → w032032 (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : w560912 L.S),
        0 ≤ ϑ →
        L.v210510 ν ϑ z ζ → L.v210510 ν ϑ (fun i => w322504.w842033 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, w510753⟩ := L.v396411 φ hφ
  obtain ⟨w306442, -, w521630, w102650, -⟩ := L.v396411 φ' hφ'
  refine ⟨Ψ, iso, ev, dg, w510753, fun {ι} _ _ ν ϑ z ζ ζ' w370961 hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (w322504.w842033 φ' (hφ' Unit) y) = dist (w322504.w842033 φ (hφ Unit) x) y :=
    fun x y => by
      rw [← w265018 φ' (hφ' Unit) (w322504.w842033 φ (hφ Unit) x), show w322504.w842033 φ' (hφ' Unit)
        (w322504.w842033 φ (hφ Unit) x) = x from w560912.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (w102650 ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.w707904 ν ϑ z (w306442 ζ') ≤ L.w707904 ν ϑ (fun i => w322504.w842033 φ (hφ Unit) (z i)) ζ' := by
    simp only [w707904, w521630, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (w102650 ζ')) w370961)
  have h4 : L.w707904 ν ϑ (fun i => w322504.w842033 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.w707904 ν ϑ z ζ := by
    simp only [w707904, ev, w265018]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) w370961)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (w306442 ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end w326873

end w357961.w080701
