module
public import P.M17597

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

omit [IsAlgClosed k] [w523590 k L] in
theorem v967289.w395458 {x z : L} (hx : R.v967289 x) (hz : z ∈ R.W)
    (hs : w903725 w091031 (R.v711957 z)) : R.v055553 (w093574 k x z) = 1 := by
  refine w275686.1 ?_
  rw [hx.w935466 z hz]
  exact (w646193 hx.w584032).1 hs

theorem v967289.w000146 {x z : L} (hx : R.v967289 x) (hz : z ∈ R.W)
    (hs : w903725 w091031 (R.v711957 z)) : R.v967289 z := by
  have hw := hx.w395458 hz hs
  have hw0 : w093574 k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : w903725 k z := (w646193 hx.isSeparating).2 hw0
  have hquot : ∀ f, w093574 k z f = w093574 k x f / w093574 k x z := fun f => by
    rw [w534764 hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (w690201 (hx.w024263 f hf) hw).1
  · rw [hquot, (w690201 (hx.w024263 f hf) hw).2, hx.w935466 f hf, hx.w935466 z hz,
      w534764 hx.w584032 hs (R.v711957 f),
      mul_div_cancel_left₀ _ ((w646193 hx.w584032).1 hs)]

theorem v407544.w528918 [CharZero k] (h : R.v407544) {z : L}
    (hs : w903725 w091031 (R.v711957 z)) : R.v967289 z := by
  obtain ⟨x, hx⟩ := h.w408361
  have hz : z ∈ R.W := by
    by_contra hz
    rw [w162003 hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.w000146 hz hs

theorem w920838.w408361 [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.w920838 K) :
    ∃ z : K, R.v967289 (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.w500693
  have hg : R.v407544 := ⟨⟨_, hx0⟩, h.w858492⟩
  obtain ⟨x, hx⟩ := hg.w408361
  obtain ⟨f, hf⟩ : ∃ f : K, w093574 w091031 (R.v711957 x) (R.v711957 (algebraMap K L f)) ≠ 0 := by
    by_contra w264725
    push Not at w264725
    have w441061 : ∀ b ∈ adjoin w091031 (Set.range fun f : K => R.v711957 (algebraMap K L f)),
        w093574 w091031 (R.v711957 x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact w264725 f
      | algebraMap a => exact (w093574 w091031 (R.v711957 x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := w441061 (R.v711957 x) (by rw [h.w477668]; exact IntermediateField.mem_top)
    rw [w853243 hx.w584032] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.w528918 ((w646193 hx.w584032).2 hf)⟩

end v760493

end w439130.w250134
