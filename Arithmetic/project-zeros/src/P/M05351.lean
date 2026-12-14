module
public import P.M63198

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580
namespace w613055

variable {e : ℝ → ℝ} {η h : ℝ}

theorem w790661 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (w108474 η h : ℤ) < |r|) : w596920 e h r = 0 := by
  by_contra w713276
  have hs := he.supp _ w713276
  have hρ : η / h ≤ (w108474 η h : ℝ) := Nat.le_ceil _
  have hr' : (w108474 η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have w062830 : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at w062830
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at w062830
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem w201114 (he : w163219 η e) (hη : 0 < η) : 1 / 8 ≤ w866209 e η h := by
  unfold w866209
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(w108474 η h : ℤ)) (w108474 η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => w596920 e h r) (fun r _ => he.nonneg _) h0
  have h1 : w596920 e h 0 = e 1 := by simp [w596920]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem w918879 (he : w163219 η e) (hη : 0 < η) : 0 < w866209 e η h := by
  linarith [w201114 (h := h) he hη]

theorem w968104 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - w108474 η h) (t + w108474 η h)) : w596920 e h (t - j) = 0 := by
  apply w790661 he hη w018422 hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem w712328 (he : w163219 η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ w879150 e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (w918879 he hη).le

theorem w685754 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - w108474 η h ∨ j₂ + w108474 η h ≤ t) : w879150 e η h j₁ j₂ t = 0 := by
  unfold w879150
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply w968104 he hη w018422 hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem w794198 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    w879150 e η h j₁ j₂ t + w879150 e η h j₂ j₃ t = w879150 e η h j₁ j₃ t := by
  unfold w879150
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end w613055
end w883580
