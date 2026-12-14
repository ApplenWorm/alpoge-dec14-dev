module
public import P.M06487

public section

noncomputable section

namespace w387988

open Complex

private lemma w093299 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) : u.re = ((1 + q₁ - q₂) / 2 : ℚ) := by
  rw [normSq_apply] at h₁ h₂
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h₂
  push_cast
  linarith

private lemma w826999 {u : ℂ} {q₁ q₂ : ℚ} (h₁ : normSq u = q₁)
    (h₂ : normSq (u - 1) = q₂) :
    u.im ^ 2 = ((q₁ - ((1 + q₁ - q₂) / 2) ^ 2 : ℚ) : ℝ) := by
  have w795422 := w093299 h₁ h₂
  rw [normSq_apply] at h₁
  push_cast at w795422 ⊢
  linear_combination h₁ - (u.re + (1 + q₁ - q₂) / 2) * w795422

private lemma w973442 {T : Set ℂ}
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∃ q : ℚ, normSq (u - v) = q) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    {w₀ : ℂ} (hw₀ : w₀ ∈ T) (w588651 : w₀.im ≠ 0) {u : ℂ} (hu : u ∈ T) :
    ∃ s t : ℚ, u = s + t * (w₀.im * I) := by
  obtain ⟨q₁, hq₁⟩ := hT u hu 0 h0
  obtain ⟨q₂, hq₂⟩ := hT u hu 1 h1
  obtain ⟨q₃, w339513⟩ := hT w₀ hw₀ 0 h0
  obtain ⟨w979212, w074592⟩ := hT w₀ hw₀ 1 h1
  obtain ⟨w789657, w267925⟩ := hT u hu w₀ hw₀
  rw [sub_zero] at hq₁ w339513
  have w851886 := w093299 hq₁ hq₂
  have w537906 := w093299 w339513 w074592
  have hsq := w826999 w339513 w074592
  set s : ℚ := (1 + q₁ - q₂) / 2
  set s₀ : ℚ := (1 + q₃ - w979212) / 2
  have w728137 : (((q₁ + q₃ - w789657) / 2 - s * s₀ : ℚ) : ℝ) = u.im * w₀.im := by
    rw [normSq_apply] at hq₁ w339513 w267925
    simp only [sub_re, sub_im] at w267925
    push_cast
    rw [← w851886, ← w537906]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((q₁ + q₃ - w789657) / 2 - s * s₀) / (q₃ - s₀ ^ 2) :=
    ⟨_, rfl⟩
  have ht' : (t : ℝ) * w₀.im = u.im := by
    rw [ht, Rat.cast_div, ← hsq, w728137]
    field_simp
  refine ⟨s, t, Complex.ext ?_ ?_⟩
  · simp [w851886]
  · simpa using ht'.symm

theorem w049153 : w545559 := by
  rintro S hS h0 h1 ⟨w, hw, w588651⟩
  have hT : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, normSq (u - v) = q := by
    intro u hu v w573381
    obtain ⟨t, ht⟩ := hS u hu v w573381
    exact ⟨t ^ 2, by rw [normSq_eq_norm_sq, ht]; push_cast; rfl⟩
  obtain ⟨q₃, w339513⟩ := hT w hw 0 h0
  obtain ⟨w979212, w074592⟩ := hT w hw 1 h1
  rw [sub_zero] at w339513
  set k : ℚ := q₃ - ((1 + q₃ - w979212) / 2) ^ 2
  have hsq : w.im ^ 2 = k := w826999 w339513 w074592
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hsq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 w588651).symm
    exact_mod_cast this
  have habs : |w.im| = √k := by rw [← Real.sqrt_sq_eq_abs, hsq]
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, w.im = ε * √k := by
    rcases abs_choice w.im with h | h
    · exact ⟨1, by rw [← habs, h]; simp⟩
    · exact ⟨-1, by rw [← habs, h]; simp⟩
  refine ⟨k, hk, fun z hz ↦ ?_⟩
  obtain ⟨s, t, hst⟩ := w973442 hT h0 h1 hw w588651 hz
  exact ⟨s, t * ε, by rw [hst, hε]; push_cast; ring⟩

end w387988
