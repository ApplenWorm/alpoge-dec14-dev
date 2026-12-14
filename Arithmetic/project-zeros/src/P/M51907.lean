module

public import P.M26907
public import P.M39691
public import P.M46463
public import P.M01431
public import P.M61255
public import P.M37910
public import P.M62235
public import P.M11702
public import P.M82972
public import P.M25458
public import P.M29616

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w092518

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w087986 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556, ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 → ∀ ν : Fin w231743.N,
      haveI := w231743.w107780
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).w646443, (R.L' p).w348346 * (R.L' p).w368455 j *
          ((R.r' : ℝ) * ((R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (4 * (Fintype.card R.w558414 : ℝ)) ≤
        (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S (.inl ν)))) w231743.q (X (.inl ν)))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, w133356⟩ := w541013.w955700 hH 2
  obtain ⟨cG, w202065⟩ := w541013.w712043 hH 3 2
  obtain ⟨w929975, hA⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w010438, hB⟩ := w560429.v761929 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w591178, hC⟩ := w560429.v384309 hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := w020015.w443571 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max w929975 w010438)) (max w591178 cS), fun w402844 hc w908345 w066321 c B => ?_⟩
  have hcF : cF ≤ w402844 := le_trans (by simp) hc
  have w344235 : cG ≤ w402844 := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA w402844 (le_trans (by simp) hc) w908345 w066321 c B
  obtain ⟨x₂, g₂⟩ := hB w402844 (le_trans (by simp) hc) w908345 w066321 c B
  obtain ⟨x₃, g₃⟩ := hC w402844 (le_trans (by simp) hc) w908345 w066321 c B
  obtain ⟨x₄, g₄⟩ := hS w402844 (le_trans (by simp) hc) w908345 w066321 c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun w231743 R hx p hp X w698149 w073787 ν => ?_⟩
  haveI := w231743.w107780
  obtain ⟨w332825, -, -, -, -, -, w928920, w538724, -, -, -, -⟩ := g₁ w231743 R (le_trans (by simp) hx)
  obtain ⟨w617340, -, -, -, -, -, -, -⟩ := g₂ w231743 R (le_trans (by simp) hx) p
  obtain ⟨w363919, -⟩ := g₃ w231743 R (le_trans (by simp) hx) p
  obtain ⟨hnr, w449104, w249481, w223311, w505035, w959106, hra, w032394⟩ := g₄ w231743 R (le_trans (by simp) hx)
  have w203611 : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have w918902 : (R.L' p).v364617 cF := w541013.v364617.mono hcF (R.w487660 p.1 p.2)
  have w539695 : (R.L' p).v364617 cG := w541013.v364617.mono w344235 (R.w487660 p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.w174129 p.1 p.2
  have w081952 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.w472339
  have w858944 : ∀ τ j, (R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j ≤ w231743.sc.n := fun τ j =>
    w541013.w231238 (w332825 p (R.w600635 (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have w730263 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).w646443 → y.2 < (R.L' p).w646443 →
      (R.L' p).flat w231743.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat w231743.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).w889942 x = (R.L' p).w889942 y → x = y := fun x y _ _ hx hy ht =>
    w541013.w283400 (w332825 p (R.w600635 (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have w800715 : ∀ τ j, j < (R.L' p).w646443 → (R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).w368455 j ≤ w231743.w182585 := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (w430360.w272756 R p (w332825 p (R.w600635 (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have w187439 : w231743.w182585 ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact w959106
  have hnn : w231743.sc.n ≤ (R.L' p).sc.n := by
    show w231743.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast w249481.trans (Nat.le_ceil _)
  have w576131 : (R.L' p).w323743 w231743.sc.n ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S (.inl ν)))) w231743.q :=
    ⟨w231743.sc.w098468, hnn, w249481, w541013.w481474.w680212 (R.L' p) w858944, w223311⟩
  have w077494 : (w231743.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (w928920 p).2.2.2
  have hX : w369767 (X (.inl ν)) := R.w208513 w073787 _
  have hF := w133356 (R.L' p) w918902 w231743.sc.n R.r' w231743.q ((R.L' p).flat w231743.a₀ (R.S (.inl ν))) w231743.w182585 (X (.inl ν))
    w231743.sc.w098468 hnr w449104 w858944 w730263 w800715 w187439 w576131 (w538724 p hp) w077494 hX
  have htA : w231743.w182585 ≤ ((R.L' p).A : ℝ) := w187439.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [w203611]; exact dvd_mul_right _ _
  have w774565 : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := w449104.trans (le_self_pow₀ w081952 (by norm_num))
  have hG := (w202065 (R.L' p) w539695 R.w600635 w231743.w246276 w231743.q R.q' X w698149 (w617340 X w698149 w073787) R.r' w231743.w182585 w505035 htA hdvd w774565
    ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S (.inl ν)))) (.inl ν) (w363919 (.inl ν))).1
  have w804405 : (R.L' p).w343060 R.w600635 ((R.L' p).P ^ R.r') X w698149 = R.w367924 X w698149 := by rw [w203611]; rfl
  have key : (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S (.inl ν)))) w231743.q (X (.inl ν)))
        ((R.w120706 p.1).v885041 (R.w378991 X w698149)) =
      (R.L' p).S.b ((R.L' p).ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S (.inl ν)))) w231743.q (X (.inl ν)))
        ((R.L' p).S.v885041 (w231743.w182585.toNNReal • (R.L' p).w343060 R.w600635 ((R.L' p).P ^ R.r') X w698149)) := by
    rw [w804405]; rfl
  have w476890 : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (4 * (Fintype.card R.w558414 : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end w920300.w092518

end
