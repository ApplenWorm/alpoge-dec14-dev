module

public import P.M54974
import P.M13674

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace v887503
open w919496 w529494
variable {L : Type*} [Lattice L] [w529494 L]

structure w408901 (F G : v887503 L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.w907786 - G.w907786
  w888895 : ∀ r, w282760 F G r = ∫ a, max (a - r) 0 ∂μ

theorem w361651 (F G : v887503 L) : ∃ μ, w408901 F G μ := by
  obtain ⟨μ, hm, hi, he, hl⟩ := w496227.w671793 (w825317 F G) (w727521 F G)
    (w958443 F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace w408901
variable {F G : v887503 L} {μ : Measure ℝ} (h : w408901 F G μ)
include h

theorem v954727 : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem w571808 : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal w529494.w725575]

theorem w188749 (r : ℝ) : w282760 G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.v954727
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (w496227.w350915 h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.w571808, ← h.w888895, w494410 F G r]
  ring

theorem w889924 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ w559117 (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.v954727
  have e (r : ℝ) : w282760 (F.shift s) G r + w282760 G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : w282760 (F.shift s) G r = w282760 F G (r - s) := by
      simp only [w282760, w488223]
      rw [← w529494.w413175 s F.pt, ← w529494.shift_add, add_sub_cancel]
    have e2 : w282760 G (F.shift s) r = w282760 G F (r + s) := by
      simp only [w282760, w488223, ← w529494.shift_add]
    rw [e1, e2, h.w888895, h.w188749]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := w496227.w691042 (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((w686134 _ G).add
      (w686134 G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [v887503.w821446, hq]; simp only [e]⟩

theorem v753082 : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.w889924 0).1

theorem w821446 : w559117 F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := v887503.ext (by simp [w529494.w535229])
  simpa [e] using (h.w889924 0).2

end w408901

theorem w450121 (s : ℝ) (F G : v887503 L) :
    w559117 (F.shift s) G ^ 2 = w559117 F G ^ 2 + 2 * s * (F.w907786 - G.w907786) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := w361651 F G
  have := h.v954727
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.w889924 s).2, h.w821446, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.v753082.add j) (integrable_const _),
    integral_add h.v753082 j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.w571808]
  ring

theorem w256936 (F G : v887503 L) : v560712 F.pt G.pt ≤ √(rank L) * w559117 F G := by
  obtain ⟨μ, h⟩ := w361651 F G
  have := h.v954727
  have hd : v560712 F.pt G.pt = w282760 F G 0 + w282760 G F 0 := by
    simp only [w282760, w529494.w535229, v560712, w919496.rel]
    rw [inf_comm G.pt]; linarith [w919496.w391512 F.pt G.pt]
  rw [hd, h.w888895, h.w188749, ← integral_add (w496227.w350915 h.integrable 0)
    (w496227.w350915 (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (w496227.w053544 (X := fun a => a) h.integrable h.v753082).trans_eq ?_
  rw [h.w571808, ← h.w821446, Real.sqrt_sq (w789930 F G)]

theorem w882347 {F G : v887503 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : w282760 F G δ = 0)
    (h₂ : w282760 G F δ = 0) :
    w559117 F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := w361651 F G
  have := h.v954727
  have w617143 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (w496227.w350915 h.integrable δ)).1 ((h.w888895 δ).symm.trans h₁)
  have w020316 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (w496227.w350915 (X := fun a => -a) h.integrable.neg δ)).1 ((h.w188749 δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [w617143, w020316] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (w789930 F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.w821446, mul_pow, Real.sq_sqrt w529494.w725575, ← h.w571808]
  exact (integral_mono_ae h.v753082 (integrable_const _) hb).trans_eq (by simp [mul_comm])

end v887503
end w357961
