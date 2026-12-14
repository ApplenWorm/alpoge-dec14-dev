module

public import P.M26907
public import P.M71220
public import P.M90750
public import P.M60244
public import P.M30507

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w092518

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w069544 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556, ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      haveI := w231743.w107780
      ∑ k, (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) - w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / 2 ≤
        (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w151183.w422543 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w151183.w745499 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := w920300.w630382.w658839 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ w402844 (le_trans (le_max_left _ _) hc) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := h₂ w402844 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) w908345 w066321 c B
  obtain ⟨x₃, hx₃⟩ := h₃ w402844 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) w908345 w066321 c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun w231743 R hx p hp X w698149 w513829 => ?_⟩
  have w874153 : (16 : ℝ) ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ w231743 R (le_trans (le_max_left _ _) hxm) p hp X w698149 w513829
  obtain ⟨hvol, hN⟩ := hx₂ w231743 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X w698149 w513829
  have hD := hx₃ w231743 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X w698149 w513829
  haveI := w231743.w107780
  have hlip := w920300.w872282.w200129 (R.w120706 p.1)
    (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) (R.w654339 X) hvol
  rw [dist_comm] at hlip
  generalize w296089 : dist (R.w654339 X)
    (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) = D at hD hlip
  generalize w070265 : dist ((R.w120706 p.1).v885041 (R.w378991 X w698149)) v887503.o = N at hN hlip
  have hD0 : 0 ≤ D := w296089 ▸ dist_nonneg
  have w595136 : 0 ≤ N := w070265 ▸ dist_nonneg
  have hxp : 0 < w231743.x := by linarith
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w939158 : 0 < Real.sqrt w231743.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ w231743.a₀ := by
    by_contra h
    push_neg at h
    have : w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h w939158) (pow_pos hxp 4)
    linarith
  have w415634 : w231743.x ^ (-25 : ℝ) = (w231743.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w734877 : w231743.x ^ (-8 : ℝ) = (w231743.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [w415634] at hD
  rw [w734877] at hS ⊢
  have w491981 : 0 < w231743.x ^ 25 := pow_pos hxp 25
  have w418287 : 0 < w231743.x ^ 8 := pow_pos hxp 8
  have w750152 : D ^ 2 * w231743.x ^ 25 ≤ w231743.I := by
    have := mul_le_mul_of_nonneg_right hD w491981.le
    rwa [mul_assoc, inv_mul_cancel₀ w491981.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ w231743.a₀ ^ 2 * w231743.I * w231743.x ^ 8 := by
    have h1 := pow_le_pow_left₀ w595136 hN 2
    have h2 : (w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 4) ^ 2 = w231743.a₀ ^ 2 * w231743.I * w231743.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * w231743.x ^ 17 ≤ (w231743.I * w231743.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * w231743.x ^ 25 ≤ w231743.I * (w231743.a₀ ^ 2 * w231743.I * w231743.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * w231743.x ^ 25 = (D ^ 2 * w231743.x ^ 25) * N ^ 2 := by ring
        _ ≤ w231743.I * N ^ 2 := mul_le_mul_of_nonneg_right w750152 (sq_nonneg _)
        _ ≤ w231743.I * (w231743.a₀ ^ 2 * w231743.I * w231743.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * w231743.x ^ 17) * w231743.x ^ 8 ≤ (w231743.I * w231743.a₀) ^ 2 * w231743.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * w231743.x ^ 17) * w231743.x ^ 8 = D ^ 2 * N ^ 2 * w231743.x ^ 25 := by ring
        _ ≤ w231743.I * (w231743.a₀ ^ 2 * w231743.I * w231743.x ^ 8) := h4
        _ = (w231743.I * w231743.a₀) ^ 2 * w231743.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 w418287
  have w911673 : (D * N * (4 * w231743.x ^ 8)) ^ 2 ≤ (w231743.I * w231743.a₀) ^ 2 := by
    have h7 : (D * N * (4 * w231743.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * w231743.x ^ 16) := by ring
    have w376869 : 16 * (D ^ 2 * N ^ 2 * w231743.x ^ 16) ≤ D ^ 2 * N ^ 2 * w231743.x ^ 17 := by
      have w004267 : 0 ≤ D ^ 2 * N ^ 2 * w231743.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * w231743.x ^ 16) ≤ w231743.x * (D ^ 2 * N ^ 2 * w231743.x ^ 16) :=
            mul_le_mul_of_nonneg_right w874153 w004267
        _ = D ^ 2 * N ^ 2 * w231743.x ^ 17 := by ring
    linarith
  have w754179 : D * N * (4 * w231743.x ^ 8) ≤ w231743.I * w231743.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 w911673
  have w206190 : D * N ≤ w231743.I * w231743.a₀ * (w231743.x ^ 8)⁻¹ / 4 := by
    have e : w231743.I * w231743.a₀ * (w231743.x ^ 8)⁻¹ / 4 = (w231743.I * w231743.a₀) / (4 * w231743.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.w120706 p.1).b
    (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
    ((R.w120706 p.1).v885041 (R.w378991 X w698149)) - (R.w120706 p.1).b (R.w654339 X) ((R.w120706 p.1).v885041 (R.w378991 X w698149)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end w920300.w092518

end
