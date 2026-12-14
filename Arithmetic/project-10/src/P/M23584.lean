module
public import P.M43053

@[expose] public section

open MvPolynomial

namespace w439130.w966260.w249689

private theorem w493105 (x : ℤ) : 0 ≤ w439130.v023688 x := Real.log_nonneg (le_max_left _ _)

private theorem w099580 : w439130.v023688 0 = 0 := by
  simp [w439130.v023688]

private theorem w262922 (x y : ℤ) : w439130.v023688 (x - y) ≤ w439130.v023688 x + w439130.v023688 y + Real.log 2 := by
  unfold w439130.v023688
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have w573381 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have w631905 : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem w112106 {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem w261400 {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem w039898 : w851483 := by
  unfold w851483
  intro ι ι' e k k' Q J F a a' he w686241 hF ha ha'
  unfold w439130.v665907 at hF ⊢
  obtain ⟨w795580, hcoeff⟩ := hF
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have w513829 : 0 ≤ J := by linarith
  have w740289 : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * w439130.v023688 c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [w099580, mul_zero]
      exact w513829
    · have h := hcoeff d
      push_cast at h
      exact h
  have w237745 : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (w261400 b)
      _ ≤ k' := by omega
  refine ⟨⟨w237745 a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := w740289 _ (w112106 he F a m)
    have h2 := mul_nonneg w307765 (w493105 ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (w237745 a ha) (w237745 a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := w740289 _ (w112106 he F a m)
    have h2 := w740289 _ (w112106 he F a' m)
    have w463900 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left w463900 w307765
    have h4 := mul_le_mul_of_nonneg_left (w262922 ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) w307765
    nlinarith

end w439130.w966260.w249689
