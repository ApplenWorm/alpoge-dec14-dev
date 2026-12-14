import P.M98206
import P.M05632
import P.M58490
import P.M00525
import P.M88072
import P.M13516

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w962823 (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem w225857 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) : ∃ Ω' M, w421579 Ω' ∧ w463224 M ∧ w733006 r Ω' = M (w733006 r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := w476725 d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem w876432 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) : ∃ (Ω' : _) (c : ℂ) (M : _), w421579 Ω' ∧ w463224 M ∧ c ≠ 0 ∧
    w733006 r Ω' = c • M (w733006 r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), w421579 Ω'' → w463224 M' → c' ≠ 0 →
      w733006 r Ω'' = c' • M' (w733006 r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ := {t | ∃ (Ω' : _) (c : ℂ) (M : _), w421579 Ω' ∧ w463224 M ∧ c ≠ 0 ∧
    w733006 r Ω' = c • M (w733006 r Ω) ∧ t = ‖w733006 r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, w463224.v122109, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact low d z s'
  have w236842 : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' w090228 e' => ?_⟩
  have h : sInf N ≤ ‖w733006 r Ω''‖ := csInf_le w236842 ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero w090228 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem reduce (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), w583508 Ω' ∧ w463224 M ∧ c ≠ 0 ∧ w733006 r Ω = c • M (w733006 r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := w876432 d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := w776711 g (Ω₁.map Complex.im) hs (1 / 2) (by norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := w720505 d z s₁ u
    obtain ⟨w264150, M₃, s₃, m₃, e₃, i₃, r₃⟩ := w225857 d z s₂
    obtain ⟨w294694, c₄, M₄, s₄, m₄, n₄, w593957, e₄⟩ := w764554 d z s₃ i
    have := h w294694 c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) w593957 (by rw [e₄, e₃, e₂]; rfl)
    rw [← w962823, ← i₃, Matrix.map_apply]
    have p : 0 < (w264150 i i).im := s₃.2.diag_pos (i := i)
    have q : ‖w264150 i i‖ ^ 2 = (w264150 i i).re ^ 2 + (w264150 i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖w264150 i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := w720505 d z s₁ u
  obtain ⟨w264150, M₃, s₃, m₃, e₃, i₃, r₃⟩ := w225857 d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).v308409 z
  refine ⟨w264150, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m', inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, w962823]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (w733006 r Ω)))) = w733006 r Ω := congrArg (fun F : End ℂ _ => F (w733006 r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end w357067.K.w196953

end
