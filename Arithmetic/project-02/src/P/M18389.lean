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
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    w496227.w671793 (w825317 F G) (w727521 F G) (w958443 F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace w408901
variable {F G : v887503 L} {μ : Measure ℝ} (h : w408901 F G μ)
include h

theorem v954727 : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem w571808 : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal w725575]

theorem w188749 (r : ℝ) : w282760 G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.v954727
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (w496227.w350915 h.integrable _) lin, ← h.w888895,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.w571808, w494410, smul_eq_mul]
  ring

theorem w889924 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ w559117 (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.v954727
  have e₁ : ∀ r, w282760 (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : w282760 (F.shift s) G r = w282760 F G (r - s) := by
      rw [w282760, w282760, ← w413175 s F.pt, ← shift_add, add_sub_cancel, w488223]
    simp only [this, h.w888895, sub_sub_eq_add_sub]
  have e₂ : ∀ r, w282760 G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : w282760 G (F.shift s) r = w282760 G F (s + r) := by rw [w282760, w282760, w488223, ← shift_add, add_comm]
    simp only [this, h.w188749, neg_add', sub_sub]
  have key := w496227.w691042 (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [w821446]
  exact (key ((w686134 _ _).add (w686134 _ _))).imp_right .symm

theorem v753082 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.w889924 0).1

theorem w821446 : w559117 F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := v887503.ext (w535229 _)
  simpa only [add_zero, zero] using (h.w889924 0).2

end w408901

theorem w450121 (s : ℝ) (F G : v887503 L) :
    w559117 (F.shift s) G ^ 2 = w559117 F G ^ 2 + 2 * s * (F.w907786 - G.w907786) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := w361651 F G
  have := h.v954727
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have w098123 : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.v753082.add lin
  rw [(h.w889924 s).2, e, integral_add w098123 (integrable_const _), integral_add h.v753082 lin,
    integral_const_mul, integral_const, h.mean, h.w571808, h.w821446, smul_eq_mul, mul_comm (rank L)]

theorem w256936 (F G : v887503 L) : v560712 F.pt G.pt ≤ √(rank L) * w559117 F G := by
  obtain ⟨μ, h⟩ := w361651 F G
  have := h.v954727
  have e : v560712 F.pt G.pt = ∫ a, |a| ∂μ := by
    have : v560712 F.pt G.pt = w282760 F G 0 + w282760 G F 0 := by simp only [w282760, w535229, w189959]
    rw [this, h.w888895, h.w188749, ← integral_add (w496227.w350915 h.integrable 0)
      (w496227.w350915 (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := w496227.w053544 h.integrable h.v753082
  rwa [← e, h.w571808, ← h.w821446, Real.sqrt_sq (w789930 F G)] at cs

theorem w882347 {F G : v887503 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : w282760 F G δ = 0) (h₂ : w282760 G F δ = 0) :
    w559117 F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := w361651 F G
  have := h.v954727
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (w496227.w350915 h.integrable δ)).1 ((h.w888895 δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (w496227.w350915 (X := fun a => -a) h.integrable.neg δ)).1 ((h.w188749 δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.v753082 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.w571808, ← h.w821446, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt w725575, mul_comm]

end v887503
end w357961
