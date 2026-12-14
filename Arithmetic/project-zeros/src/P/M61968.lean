module

public import P.M11976
public import P.M90014
public import P.M35463

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w430739 (hC : w636409 (w761053 L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ w761053 L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, w640087⟩ := w334448 (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := w640087 X hX
  by_contra w713276
  push_neg at w713276
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → w761053 L 1 p = 0 := by
    intro p hp w982313 hp2
    by_contra h0
    have hpos : 0 < w761053 L 1 p := lt_of_le_of_ne (w008469 1 p) (Ne.symm h0)
    have h1 := w206401 hpos
    have h2 := w713276 p hp h1 w982313
    linarith
  have w974735 := w872510 (w761053 L) (fun c p => w008469 c p)
    (fun c p => w425270 c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end w920300.w953319
