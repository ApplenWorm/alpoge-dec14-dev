module

public import P.M40236
import P.M27479
import P.M19620
import P.M27767
import P.M88122
import P.M14974
import P.M10674

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w379801.w847972 {h : v166225 L} {c : v916385 h.toExt} (S : ∀ p : v921748 L, w379801 h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.w152852 y' ∧ w510657 y' δ (R + 2 * δ) ∧ h.v319926 y' ≤ h.v319926 y ∧ dist y' y ≤ 2 * δ ∧
      |y'.v463997| ≤ 2 * δ ∧ w225675 (w962033 y') ≤ w225675 (w962033 y) + 2 * δ ∧
      ∀ ν : w055296 S, ν.w878712 y' ≤ ν.w878712 y +
        4 * δ * (v384309 S ν.supp + ∑ p ∈ ν.supp, h.w866283 p * dist (ν.n p) v887503.o) := by
  have hy' : h.IsRat y R (h.v319926 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, w631577, w777156, w291673, w721472, w554065⟩ := w883580.Field.w553956.v189190 hy' hδ le_rfl
  have hm := w883580.Field.w553956.w136977 h.toExt
  have hy0 : y.v463997 = 0 := hy.mean
  have hyc : y.w219048 = y := w883580.w738729 hy0
  have hdc : dist w.w219048 y ≤ 2 * δ := by
    have e := w560912.w473092 hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, w631577, ⟨w777156.1, w777156.2.1, w777156.2.2⟩, w291673, w721472, w554065, ?_, ?_⟩
  · have e := w849039.w188791 w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) v887503.o) := by
      intro p _
      have ho := (S p).w665885 w.w219048 y (w560912.w432460 hm w) hy0
      rw [← (S p).w525156 w] at ho
      have hb := w883580.w157526 (S p).v485645 (w560912.w432460 hm w) hy0 (ν.w907786 p)
      have hbc : (S p).b w.w219048 (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).v485645.w110835 1 (-w.v463997) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.w219048 (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.w219048 y * dist (ν.n p) v887503.o at hb
      rw [hbc] at hb
      have hlen := (S p).w017880
      have w579870 : 0 ≤ dist (ν.n p) v887503.o := dist_nonneg
      have e1 : dist w.w219048 y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.w219048 y * dist (ν.n p) v887503.o ≤ 2 * δ * dist (ν.n p) v887503.o :=
        mul_le_mul_of_nonneg_right hdc w579870
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have w560602 : 0 ≤ δ * dist (ν.n p) v887503.o := mul_nonneg hδ.le w579870
      nlinarith
    have hwt : ∀ p : v921748 L, 0 ≤ h.w866283 p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.w866283 p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.w866283 p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) v887503.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.w866283 p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) v887503.o)) =
        ∑ p ∈ ν.supp, h.w866283 p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.w866283 p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.w866283 p * dist (ν.n p) v887503.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [w055296.w878712, v384309]
    nlinarith [hs, hsplit, w291673]

theorem v166225.w020176 (h : v166225 L) (y z : h.W.M.F) : w225675 (w962033 (y ⊞₂ z)) ≤ w225675 (w962033 y) + w225675 (w962033 z) := by
  obtain ⟨w451763, -, hdy⟩ := h.w212095 y
  obtain ⟨w990699, -, w441784⟩ := h.w212095 z
  have hN : w521195 (h.v708981 y ⊞₂ h.v708981 z) := h.w038301.2.1 _ _ w451763 w990699
  have hp0 : w962033 (h.v708981 y ⊞₂ h.v708981 z) = 0 := (w080701.w999140 _).1 hN
  calc w225675 (w962033 (y ⊞₂ z)) ≤ w225675 (w962033 (h.v708981 y ⊞₂ h.v708981 z)) + dist (y ⊞₂ z) (h.v708981 y ⊞₂ h.v708981 z) :=
        w849039.w188791 _ _
    _ = dist (y ⊞₂ z) (h.v708981 y ⊞₂ h.v708981 z) := by rw [hp0]; simp [w225675]
    _ ≤ dist y (h.v708981 y) + dist z (h.v708981 z) := w933315 _ _ _ _
    _ = w225675 (w962033 y) + w225675 (w962033 z) := by rw [dist_comm y, hdy, dist_comm z, w441784]

end w920300
