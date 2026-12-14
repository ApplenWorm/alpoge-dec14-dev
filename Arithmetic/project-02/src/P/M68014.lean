import P.M26430

namespace w439130.w902588

namespace w689258

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem v511322 (P : w877358 k F) : P.v121985 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold w877358.v121985
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold w877358.w600707
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem w865025 (hc : w325526) [w030724 k F] [CharZero k] (P : w877358 k F) (z f : F)
    (D : Derivation k F F) (hz : P.v121985 z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.v121985 f ≠ 0) (hf : f ≠ 0) : P.v121985 (D f) = P.v121985 f - 1 := by
  have h1 : P.v121985 (1 : F) = 0 := by simpa using hc.w041664 k F P 1 one_ne_zero
  have hc1 : P.v010477 z 0 1 = 1 :=
    (hc.w368870 k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have w197245 := (hc.w078483 k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at w197245
  have w800715 : ∀ i < P.v121985 f - 1, P.v010477 z i (D f) = 0 := by
    intro i hi
    rw [w197245 i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.v010477 z (P.v121985 f - 1) (D f) ≠ 0 := by
    rw [w197245, show P.v121985 f - 1 + 1 - P.v121985 f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.v121985 f - 1 - 0 + 1 = P.v121985 f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.w604795 k F P z f hz hf).2
  obtain ⟨hlt, w713276⟩ := hc.w604795 k F P z (D f) hz hDf
  rcases lt_trichotomy (P.v121985 (D f)) (P.v121985 f - 1) with h | h | h
  · exact absurd (w800715 _ h) w713276
  · exact h
  · exact absurd (hlt _ h) htop

theorem w148204 (hc : w325526) [w030724 k F] [CharZero k] (X : Frame k F) (P : w877358 k F) (f : F)
    (hf : X.D f = 1) (hn : P.v121985 f ≠ 0) : X.K P = P.v121985 f - 1 := by
  obtain ⟨z, hz⟩ := hc.w477299 k F P
  have w100591 : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, v511322] at hz
      exact zero_ne_one hz
    · rw [hc.w041664 k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.w348956 k F z w100591
  have w728137 : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.w302471 k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.w633397 k F P _ _ (left_ne_zero_of_mul_eq_one w728137)
    (right_ne_zero_of_mul_eq_one w728137)
  rw [w728137, show P.v121985 (1 : F) = 0 by simpa using hc.w041664 k F P 1 one_ne_zero] at hmul
  have hd := w865025 hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one w728137) hn w029106
  rw [hc.w381394 k F X P z hz]
  omega

end w689258

open IntermediateField w689258

theorem w482464 : w641749 := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : w030724 L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, w472461⟩ := hπ
  have key : ∀ c : L, w553964 (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      w553964 (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.v791575 N := by
    intro c w713276
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, w472461 b] at w713276 ⊢
    have hn : (π b).v121985 (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at w713276
      simp at w713276
    rw [w148204 hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have w399561 : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [w553964] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le w399561 hcle))
    have hlg : 0 ≤ w553964 (b.1 t) := by
      simp only [w553964, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end w439130.w902588
