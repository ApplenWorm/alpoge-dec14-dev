module

public import P.M10332

public section

namespace w387988

open WeierstrassCurve Affine

private def w865691 (s t u a b : ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
  (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
  (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
  (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
  (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

private lemma w865691.swap {s t u a b : ℝ} (h : w865691 s t u a b) : w865691 s t u b a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨fun r hr hu hs ht ↦ (h₁ r hr hu hs ht).symm, fun r hr hu hs ht ↦ (h₂ r hr hu hs ht).symm,
    fun hu h ↦ ?_, fun hu ht ↦ ?_, fun hs ht hu ↦ (h₅ hs ht hu).symm⟩
  · rw [Multiset.pair_comm, h₃ hu h]
  · rw [Multiset.pair_comm, h₄ hu ht]

private lemma w165436 {a b w r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hab : a * b ≤ r ^ 2)
    (hw : w ≤ r) (w713276 : a ≠ b → w = max a b) : a ≤ r ∧ b ≤ r := by
  rcases eq_or_ne a b with rfl | h
  · have : a ≤ r := by nlinarith
    exact ⟨this, this⟩
  · exact max_le_iff.mp (w713276 h ▸ hw)

private lemma w355008 {s t u a b w : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw₀ : 0 ≤ w) (hw : w ≤ max a b) (w713276 : a ≠ b → w = max a b) (hs : s = u * (a * b))
    (ht : t = u * w) : w865691 s t u a b := by
  subst hs ht
  have hle : ∀ r : ℝ, 0 < r → u * (a * b) ≤ r ^ 2 * u → u * w ≤ r * u → a ≤ r ∧ b ≤ r :=
    fun r hr hs ht ↦ w165436 ha hr (by nlinarith) (by nlinarith) w713276
  refine ⟨fun r hr _ hs ht ↦ ?_, fun r hr _ hs ht ↦ hle r hr hs ht, fun _ h ↦ ?_,
    fun h ↦ absurd h hu.ne', fun hs ht hu' ↦ ?_⟩
  · obtain ⟨w870350, w751357⟩ := hle r hr hs.le ht
    have hab : a * b = r ^ 2 := by nlinarith
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_right w870350 hb, mul_le_mul_of_nonneg_left w751357 ha]
  · have hlt : a * b < w ^ 2 := by
      refine lt_of_mul_lt_mul_left (a := u ^ 2) ?_ (sq_nonneg u)
      linarith [show u * (a * b) * u = u ^ 2 * (a * b) by ring,
        show (u * w) ^ 2 = u ^ 2 * w ^ 2 by ring]
    have hab : a ≠ b := by
      rintro rfl
      rw [max_self] at hw
      nlinarith
    have hw' := w713276 hab
    have hw0 : w ≠ 0 := by rintro rfl; nlinarith [mul_nonneg ha hb]
    rw [mul_div_cancel_left₀ _ hu.ne', mul_div_mul_left _ _ hu.ne']
    rcases le_total a b with h | h
    · rw [max_eq_right h] at hw'
      subst hw'
      rw [mul_div_cancel_right₀ _ hw0, Multiset.pair_comm]
    · rw [max_eq_left h] at hw'
      subst hw'
      rw [mul_div_cancel_left₀ _ hw0]
  · have h₁ : 1 ≤ a * b := by nlinarith
    have h₂ : w ≤ a * b := by nlinarith
    rcases eq_or_ne a b with rfl | h
    · have : 1 ≤ a := by nlinarith
      exact ⟨this, this⟩
    · have := w713276 h
      have := le_max_left a b
      have := le_max_right a b
      constructor <;> nlinarith

private lemma w820342 {s t b : ℝ} (ht : 0 < t) (hs : s = t * b) :
    w865691 s t 0 1 b := by
  subst hs
  refine ⟨fun _ _ h ↦ absurd h (lt_irrefl 0), fun _ _ h ↦ absurd h (lt_irrefl 0),
    fun h ↦ absurd h (lt_irrefl 0), fun _ _ ↦ ?_, fun _ h _ ↦ ⟨le_rfl, ?_⟩⟩
  · rw [mul_div_cancel_left₀ _ ht.ne']
  · nlinarith

private lemma w937646 (s : ℝ) : w865691 s 0 0 1 1 :=
  ⟨fun _ _ h ↦ absurd h (lt_irrefl 0), fun _ _ h ↦ absurd h (lt_irrefl 0),
    fun h ↦ absurd h (lt_irrefl 0), fun _ h ↦ absurd h (lt_irrefl 0), fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

private lemma w212167 (w573381 : IsNonarchimedean v) {R R' : W.toAffine.Point}
    {c S T U : K} (hc : c ≠ 0) (h : c • R.sym2x R' = ![S, T, U]) :
    w865691 (v S) (v T) (v U) (v (R.xRep 0)) (v (R'.xRep 0)) := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have hc' : 0 < v c := v.pos hc
  match R, R' with
  | 0, 0 =>
    simp only [Point.sym2x_zero_zero] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simp [← h₁, ← h₂, w937646]
  | 0, .some x y hxy =>
    simp only [Point.sym2x_zero_some] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simpa [← h₀, ← h₁, ← h₂] using w820342 hc' (map_mul v c x)
  | .some x y hxy, 0 =>
    simp only [Point.sym2x_some_zero] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simpa [← h₀, ← h₁, ← h₂] using (w820342 hc' (map_mul v c x)).swap
  | .some x y hxy, .some x' y' hxy' =>
    simp only [Point.sym2x_some_some] at h₀ h₁ h₂
    simp at h₀ h₁ h₂
    simp only [← h₀, ← h₁, ← h₂, Point.xRep_some, Matrix.cons_val_zero, map_mul]
    refine w355008 hc' (v.nonneg x) (v.nonneg x') (v.nonneg _) (w573381 x x') (fun w713276 ↦ ?_)
      rfl rfl
    exact w573381.add_eq_max_of_ne (map_neg_eq_map v) w713276

theorem w371932 : w134413 := by
  intro K _ v W w573381 P Q hP hQ s t u a b hs ht hu ha hb
  classical
  subst hs ht hu ha hb
  rcases P with _ | ⟨w130748, w917920, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨xQ, yQ, hQ'⟩
  · exact (hQ rfl).elim
  obtain ⟨c, hc, h⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (.some w130748 w917920 hP') (.some xQ yQ hQ')
  rw [Point.addSubMap_sym2x_some_some] at h
  have key := w212167 w573381 hc h
  rw [map_pow] at key
  exact key

end w387988
