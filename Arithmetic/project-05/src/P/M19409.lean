module
public import P.M61903

@[expose] public section

namespace w387988

private lemma w588836 {h : ℝ} {k M : ℕ} (hk : k ≤ M) (hM : 0 < M)
    (hh : h < 1 / ((M : ℝ) ^ 2)) : (k : ℝ) ^ 2 * h ≤ 1 := by
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  rcases le_or_gt 0 h with h0 | h0
  · have w433931 : (k : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
    calc (k : ℝ) ^ 2 * h ≤ (M : ℝ) ^ 2 * h := mul_le_mul_of_nonneg_right w433931 h0
      _ ≤ (M : ℝ) ^ 2 * (1 / (M : ℝ) ^ 2) := by     gcongr
      _ = 1 := by field_simp
  · have : (k : ℝ) ^ 2 * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
    linarith

theorem w424549 : w401601 := by
  intro w337904 w540136 w725415 A B hD H hH P hP
  set M : ℕ := w072140 (1 + w004530 * H) + 1 with w357003
  have hden : ((w361154 H : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
    simp [w361154, w357003]
  rw [hden]
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have w931902 : 0 < M := Nat.succ_pos _
  let f : ℕ → w131508 A B := fun k ↦ (k + 1) • P
  have hinj : Function.Injective f := by
    intro a b hab
    have := (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP) hab
    omega
  let s : Finset (w131508 A B) := (Finset.range M).image f
  have hcard : s.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hbound : ∀ Q ∈ s, Q.naiveHeight ≤ ((1 + w004530 * H : ℕ) : ℝ) := by
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
    have w433931 : k + 1 ≤ M := Finset.mem_range.mp hk
    have hq := w540136 A B hD P ((k + 1 : ℕ) : ℤ)
    rw [natCast_zsmul] at hq
    have hcan : w633609 (f k) ≤ 1 := by
      change w633609 ((k + 1) • P) ≤ 1
      rw [hq]
      push_cast
      exact_mod_cast w588836 (h := w633609 P) w433931 w931902 hlt
    have hc := w337904 A B hD (f k)
    have hab := (abs_le.mp hc).1
    have w091241 : w444119 A B ≤ (H : ℝ) := hH
    have w376869 : (w004530 : ℝ) = 8 := by norm_num [w004530]
    rw [w376869] at hab
    push_cast
    rw [w376869]
    linarith
  have := w725415 A B hD (1 + w004530 * H) s hbound
  omega

end w387988
