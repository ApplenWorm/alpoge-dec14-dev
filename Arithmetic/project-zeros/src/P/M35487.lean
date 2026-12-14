module

public import P.M08347
public import P.M57559

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.w607123 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∃ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) ∧
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      (∀ p ∈ R.w361913,
        ∑ b, (((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 (v p b)) + (R.L' p).v167553 (R.w147888 p.1 p.2 b)) -
            (w231743.I + 1) * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) ≤
          (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149))) ∧
      ∀ p ∈ R.w002556,
        ∑ ν : Fin w231743.N, (R.r' * w231743.a₀ * w917169 (Real.log w231743.x) (R.S (.inl ν)) -
            w231743.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) ≤
          (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w497097.w160862 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w497097.w921698 hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ w402844 (le_of_max_le_left hc) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := h₂ w402844 (le_of_max_le_right hc) w908345 w066321 c B
  refine ⟨max x₁ x₂, fun w231743 R hx => ?_⟩
  obtain ⟨v, w573381, hg⟩ := hx₁ w231743 R (le_of_max_le_left hx)
  exact ⟨v, w573381, fun X w698149 w073787 => ⟨hg X w698149 w073787, hx₂ w231743 R (le_of_max_le_right hx) X w698149 w073787⟩⟩

end w920300
