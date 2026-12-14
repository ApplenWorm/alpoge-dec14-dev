import P.M68327

noncomputable section
namespace w439130.v861911
open w313156 w351061 NumberField Height MvPolynomial Module V V.v878938 System

private theorem w285437 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem w135889 : w599146 := by
  intro w511153 w683356 w580392 euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := w511153 S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose w201609 hCf using hG
  obtain ⟨e, H, hH, w740289, w167635⟩ := hcov G
  obtain ⟨c, hc⟩ := w683356 S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |w201609 j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v w795580 hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, w740289, hx⟩
  right
  obtain ⟨j, z, w382856, w500641, hzx⟩ := w167635 F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, w618899⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) w795580 F rfl x v z hyp hn w382856 w500641 hzx α γ hα hγ
  have w107972 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
  have w313712 : z.val 1 = 1 := by
    rw [w107972 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, w485692 S.β x b := by
    refine w580392 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, w313712]
    · intro i
      rcases (M j).w734224 i with h | ⟨l, h⟩
      · left
        simp only [h, w313712]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, w107972 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := w285437 F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : w201609 j (finrank ℚ F) w795580 ≤ ∑ i, |w201609 i (finrank ℚ F) w795580| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (w201609 i (finrank ℚ F) w795580))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have w911673 := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left w795580]
  nlinarith

end w439130.v861911
