module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial

namespace w089799

theorem w528300 (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : w260135 ≃ₐ[ℚ] w260135} {n : ℕ} {a s : ℚ}

theorem w651285 (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    w284285 σ w ∈ w447486 n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [w447486, Set.mem_ofPred_eq, hσ, w528300]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem w419896 (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ w960669 n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [w960669, Set.mem_ofPred_eq, w528300]

theorem w999774 (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    w284285 σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem w814814 (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    w284285 σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem w294024 (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, w284285 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem w599792 (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : w447486 n a κ c ⊆ S) :
    w960669 n (κ / r) c ⊆ w284285 σ ⁻¹' S := by
  intro w hw
  rw [w419896] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((w651285 hσ κ c w).2 ⟨?_, h2⟩)
  have w918091 : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos w918091]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem v640107 (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : w447486 n a κ c ⊆ S) : w386538 (w284285 σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((w651285 hσ κ c z).2 ⟨?_, ?_⟩)⟩
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    have h1 : 1 < (z.2 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (hN.trans h2)
    have hA : |(z.1 : ℝ)| ≤ |(A : ℝ)| * z.2 := by
      have : |z.1| ≤ A * z.2 := hz
      have : |(z.1 : ℝ)| ≤ A * z.2 := by exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hB : |(s : ℝ)| * |(A : ℝ)| < κ * z.2 := by
      rw [mul_comm κ, ← div_lt_iff₀ hκ]
      exact (le_max_right _ _).trans_lt (hN.trans h2)
    calc |(s : ℝ)| * |(z.1 : ℝ)| ≤ |(s : ℝ)| * (|(A : ℝ)| * z.2) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = (|(s : ℝ)| * |(A : ℝ)|) * z.2 := by ring
      _ ≤ (κ * z.2) * z.2 := mul_le_mul_of_nonneg_right hB.le (by linarith)
      _ = κ * (z.2 : ℝ) ^ 2 := by ring
      _ ≤ κ * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hn) hκ.le
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hN.trans h2)

theorem w529835 {σ₁ σ₂ : w260135 ≃ₐ[ℚ] w260135} (w249129 : ∀ z, w284285 σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (w873795 : ∀ z, w284285 σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    w447486 n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      w284285 σ₁ '' w960669 n κ₁ c₁ ∪ w284285 σ₂ '' w960669 n κ₂ c₂ ∪ w284285 σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : w260135 ≃ₐ[ℚ] w260135) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, w284285 τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ w960669 n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← w814814 hτ htne z, w651285 hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have w382720 : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [w419896]
    refine ⟨hpos, ?_, lt_of_le_of_lt hc' hz2⟩
    have hb' : |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := by
      simp only at hb
      have h3 : |(s : ℝ)| * |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤
          |(s : ℝ)| * (min κ₁ κ₂ * (z.2 : ℝ) ^ n) := by linarith
      exact le_of_mul_le_mul_left h3 hs'
    calc (((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)
          ≤ |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| := le_abs_self _
      _ ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := hb'
      _ ≤ κ' * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hκ' (by positivity)
  rcases lt_trichotomy ((z.1 - a * z.2 ^ n) / s) 0 with h | h | h
  · refine Or.inl (Or.inr ⟨_, key σ₂ (-s) κ₂ c₂ (by push_cast; exact abs_neg _) (min_le_right _ _)
      (le_max_right _ _) w873795 ?_, w814814 w873795 (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, w814814 w249129 hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) w249129 h,
      w814814 w249129 hs z⟩)

theorem v992182 (hL : w415724) (hT : v652689) {f : w260135} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, w284285 σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : w447486 n a κ c ⊆ S)
    (w018716 : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, w284285 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (w795580 : 3 ≤ f.totalDegree) (w869464 : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (w059454 : (σ f).degreeOf 0 = f.degreeOf 0) (w446516 : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : w739112 (σ f) n) :
    w733592 f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ w731249 f (w284285 σ '' w960669 n κ' c') ∧
      w731249 f (w284285 σ '' {z | |z.1| ≤ 0}) := by
  have h0 := w999774 hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ w386538 (w284285 σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(w446516 rfl).symm ▸ w795580, by norm_num⟩
    · exact Or.inr (v640107 hσ (by omega) hκ hS)
  rcases hst (w284285 σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, w599792 hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', w217862⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 w018716 w217862,
      (hT σ f _ h0).2.2.2.2.2.2 w018716 ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(w446516 rfl).symm ▸ w795580, by norm_num⟩
    · have := w869464.resolve_left hn1
      omega

end w089799

open w089799 in
theorem w014413 : w291210 := by
  intro hL hT hC f n μ a S hf hn w326665 w795580 w869464 w403735
  obtain ⟨κ, c, hκ, hc, hS⟩ := w326665
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, w249129, w729750, w882212, w429525, w950988⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, w873795, w402454, w484744, w497355, w951260⟩ := hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases v992182 hL hT w249129 hn hr rfl hκ hc hS (w294024 w249129 1 (by push_cast; field_simp))
      w795580 w869464 w429525 w950988 (w403735 _ w729750 w882212) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases v992182 hL hT w873795 hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (w294024 w873795 (-1) (by push_cast; field_simp)) w795580 w869464 w497355 w951260
      (w403735 _ w402454 w484744) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (w529835 w249129 w873795 hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end w439130.v648205.w626428
