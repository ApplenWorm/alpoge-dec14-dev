module

public import P.M97387
public import P.M59638
public import P.M27767
public import P.M98724

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w105722
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w763920 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 (v908891 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, v690086.w950391 h u' ∧ w560912.w880964 (t • w851296 h.W Z) u' ∧
      (∀ y : h.W.M.F, v050344 Z y → w560912.w746031 (t • w851296 h.W Z) u' y) ∧
      ∀ y : h.W.M.F, w521195 y → v050344 Z' y → w560912.w746031 (t • w851296 h.W Z) u' y := by
  haveI : h.W.IsDense := h.w175832
  obtain ⟨w760178, hIs, w479898⟩ := w369767.w503276 w512847.v206528 w512847.v255836
  have htop : w760178.top h.W = w851296 h.W Z := w036615.Is.top (W := h.W) hIs
  have w339905 : w560912.w880964 (w851296 h.W Z) (w760178.v480196 h.W) := by
    rw [← htop]
    exact w036615.w224517 (W := h.W) w760178
  refine ⟨t • w760178.v480196 h.W, (w883580.Field.v690086.w242078 w760178).smul t, w339905.smul t, ?_, ?_⟩
  · intro y hy
    have hk : w560912.w746031 (w851296 h.W Z) (w760178.v480196 h.W) y := by
      rw [← htop]
      exact w036615.w626181 (W := h.W) (v050344.on hy (le_of_eq hIs.symm))
    exact w339905.w305559 hk t
  · intro y _ hy
    have hk : w560912.w746031 (w851296 h.W Z) (w760178.v480196 h.W) y := by
      rw [← htop]
      exact w036615.w043260 (W := h.W) (v050344.v187697 (W := h.W) hy w479898)
    exact w339905.w305559 hk t

end w920300.w379801.w105722
