module

public import P.M10332

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve

private theorem w684110 {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : w420111 (W.baseChange K) = algebraMap F K (w420111 W) := by
  simp [w420111, baseChange, map_c₄, map_Δ]

private theorem w525407 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem w138323 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (w525407 _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem w620968 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    w698702 w (0 : F) = 0 := by
  simp [w698702]

theorem w698965 : w583139 := by
  classical
  intro w855606 hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have w703701 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have w401770 : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ w138323 w703701 (w525407 _)
      (w525407 _) (w525407 _) (w525407 _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply w703701, one_pow] at h
    norm_num at h
  refine ⟨w401770, fun w => ?_⟩
  obtain ⟨v, q, w573381, hq, hvx⟩ := w855606 F w
  have w462571 (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * w698702 w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨w740289, w657095⟩ := hclosed _ v _ w573381 w703701 p T hp hp3 hT
  rw [w684110, ← hρ] at w740289 w657095
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (w420111 W)) ≤ 1 := by
      by_cases hj0 : w420111 W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := w740289 hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, w462571 _ _ (by norm_num), hvx _ w401770,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : w420111 W ≠ 0 := fun h => by simp [h, w620968] at hj
    rcases w657095 (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [w462571 _ _ hj0, hvx _ w401770, hle, hp1] at h
      linarith
    · right
      rw [w462571 _ _ w401770, w462571 _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end w387988
