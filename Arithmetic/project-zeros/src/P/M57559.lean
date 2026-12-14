module

public import P.M02426
public import P.M26218
public import P.M51907
public import P.M89995

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.w921698 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      ∀ p ∈ R.w002556,
        ∑ ν : Fin w231743.N, (R.r' * w231743.a₀ * w917169 (Real.log w231743.x) (R.S (.inl ν)) -
            w231743.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) ≤
          (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w092518.w069544 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w092518.v758983 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := w092518.w087986 hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := w092518.w304182 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ w402844 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) w908345 w066321 c B
  obtain ⟨x₂, g₂⟩ := h₂ w402844 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) w908345 w066321 c B
  obtain ⟨x₃, g₃⟩ := h₃ w402844 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) w908345 w066321 c B
  obtain ⟨x₄, g₄⟩ := h₄ w402844 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) w908345 w066321 c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun w231743 R hx X w698149 w073787 p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hB := g₁ w231743 R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X w698149 w073787
  have hP := g₂ w231743 R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X w698149 w073787
  have hF := g₃ w231743 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X w698149 w073787
  have hN := g₄ w231743 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (w231743.I : ℝ) * w231743.a₀ * w231743.x ^ (-8 : ℝ) := by
    have w512847 : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.w472339
    have hh : 0 ≤ w231743.h := le_trans (pow_nonneg w512847 _) R.w723118
    have ha : 0 ≤ w231743.a₀ := by unfold w177254.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (w231743.I : ℝ) * w231743.a₀ * w231743.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.w558414 : ℝ) * (ε / (2 * (Fintype.card R.w558414 : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.w558414) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.w558414 := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.w558414 : ℝ) * (ε / (2 * (Fintype.card R.w558414 : ℝ))) = ε / 2 * ((Fintype.card R.w558414 : ℝ) / (Fintype.card R.w558414 : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.w558414 : ℝ) = (w231743.N : ℝ) + (Fintype.card (Fin w231743.I × Fin R.v958648) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (w231743.N : ℝ) * (ε / (4 * (Fintype.card R.w558414 : ℝ))) + (w231743.N : ℝ) * (ε / (4 * (Fintype.card R.w558414 : ℝ))) +
      (Fintype.card (Fin w231743.I × Fin R.v958648) : ℝ) * (ε / (2 * (Fintype.card R.w558414 : ℝ))) ≤ ε / 2 := by
    have h2 : (w231743.N : ℝ) * (ε / (4 * (Fintype.card R.w558414 : ℝ))) + (w231743.N : ℝ) * (ε / (4 * (Fintype.card R.w558414 : ℝ))) +
        (Fintype.card (Fin w231743.I × Fin R.v958648) : ℝ) * (ε / (2 * (Fintype.card R.w558414 : ℝ))) = ((w231743.N : ℝ) + (Fintype.card (Fin w231743.I × Fin R.v958648) : ℝ)) * (ε / (2 * (Fintype.card R.w558414 : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have w317265 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 w317265 a2 hB ⊢
  linarith

end w920300
