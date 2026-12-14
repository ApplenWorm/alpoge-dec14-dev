module

public import P.M26907
public import P.M09036
public import P.M60244
public import P.M64965
public import P.M30507

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w263595.w842991

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w533391 {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (w579870 : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have w754179 : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have w429335 : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have w484462 : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, w754179]; exact hd.trans (mul_le_mul_of_nonneg_left w429335 hI)
    nlinarith
  have w376869 : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul w484462 hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, w376869]

theorem v431274 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      ∀ p ∈ R.w361913,
        (R.w120706 p.1).b (R.w654339 X ⊞₂ R.w350316 X w698149) ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) ≤
          (R.w120706 p.1).b
              ((haveI := w231743.w107780
                w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) ⊞₂
                R.w350316 X w698149)
              ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) +
            w231743.I * w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := w920300.w630382.w658839 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := w920300.w468437.w437938 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ w402844 (le_of_max_le_left w380836) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ w402844 (le_of_max_le_right w380836) w908345 w066321 c B
  refine ⟨max 1 (max x₁ x₂), fun w231743 R hx v w573381 X w698149 w073787 p hp => ?_⟩
  have hx1 : 1 ≤ w231743.x := (le_max_left _ _).trans hx
  have hd := hx₁ w231743 R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X w698149 w073787
  have hN := hx₂ w231743 R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => w573381 p b)
    X w698149 w073787
  have w749115 : w357961.v296260 (w231743.w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w231743.w.W.mass
  have hvol := ((R.w120706 p.1).v485645.w453492 (R.w131330 p.1 p.2 (v p) X w698149) (R.w131330 p.1 p.2 (v p) X w698149)).2.1
  have hdn : dist ((R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149)) v887503.o ≤ w225675 (R.w131330 p.1 p.2 (v p) X w698149) := by
    have h0 := (R.w120706 p.1).v485645.w128974 (R.w131330 p.1 p.2 (v p) X w698149)
    have h2 := w560912.w643623 w749115 (R.w131330 p.1 p.2 (v p) X w698149)
    have h3 := w603083 (R.w131330 p.1 p.2 (v p) X w698149).w219048
    have h4 := w603083 (R.w131330 p.1 p.2 (v p) X w698149)
    have h5 : w225675 (R.w131330 p.1 p.2 (v p) X w698149).w219048 ≤ w225675 (R.w131330 p.1 p.2 (v p) X w698149) := by
      nlinarith [sq_nonneg (R.w131330 p.1 p.2 (v p) X w698149).v463997]
    exact h0.le.trans h5
  haveI := w231743.w107780
  have hl := w920300.w872282.w200129 (R.w120706 p.1) (R.w654339 X ⊞₂ R.w350316 X w698149)
    ((w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) ⊞₂ R.w350316 X w698149)
    hvol
  have w046396 : dist (R.w654339 X ⊞₂ R.w350316 X w698149)
      ((w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) ⊞₂
        R.w350316 X w698149) ≤
      dist (R.w654339 X) (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) := by
    simpa using w933315 (R.w654339 X) (R.w350316 X w698149)
      (w381257 Finset.univ fun k => R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k)) (R.w350316 X w698149)
  have hI : (0 : ℝ) ≤ w231743.I := Nat.cast_nonneg _
  have key := w533391 hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right w046396 (dist_nonneg (x := (R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149))
    (y := v887503.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end w920300.w263595.w842991

end
