module
public import P.M83298

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027
open Module w351061 Filter w439130.V.w564828.v786994

theorem w444801 (𝒮 : w192698) : 0 ≤ 𝒮.η := by
  obtain ⟨i, w513829, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) w513829]

theorem w406004 (dichotomy : w870039) (mono : w316587) (step : w286896)
    (w926195 : w248512) (space : w501200) (𝒮 : w192698) :
    ∀ (r : ℕ) (X : w156643 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.w302273 Φ → X.w901989 v → X.w481695 Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ w573381
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, w977992⟩ : ∃ lam : ℝ, lam = (X.w481695 Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have w605702 : 0 < lam := by rw [w977992]; exact div_pos (by linarith) (by positivity)
  have hint : X.w465757 v := by
    refine w926195 𝒮 X Φ r v lam w605702 hΦ w573381 ?_
    intro Φ' w763155 hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) w763155 w573381.1 lam w605702 with w365541 | hbasis
    · exfalso
      obtain ⟨X'', w062325, r'', v'', w240091, w876295, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) w763155 w573381 w365541
      have h1 := ih r'' w240091 X'' w062325 v'' w876295 hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ w763155 hsub w573381.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 w605702.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.w481695 Φ v - 𝒮.η) / 2) := by
        rw [w977992]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ w573381.1 hint)

theorem w622439 : w484859 := by
  intro w793227 dichotomy mono step w926195 space 𝒮 X Φ hΦ ε hε
  have hη := w444801 𝒮
  have hD : X.w901989 X.D := (w793227 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with w365541 | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', w763155, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD w365541
    have h1 := w406004 dichotomy mono step w926195 space 𝒮 r' X' Φ' v' w763155 hv'
    have h0 : X.w481695 Φ X.D = 0 := by simp [w156643.w481695]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have w159613 : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, w159613] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end w439130.V.w564828.v131027
