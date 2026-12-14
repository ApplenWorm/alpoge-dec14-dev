module
public import P.M27272
public import P.M84243

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem w282741 :
    ∃ S : Set SL(2, ℤ), (∀ γ ∈ S, ∀ γ' ∈ S, γ 1 = γ' 1 → γ = γ') ∧
      ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d := by
  classical
  let pick : (Fin 2 → ℤ) → SL(2, ℤ) := fun r =>
    if h : ∃ γ : SL(2, ℤ), γ 1 = r then h.choose else 1
  have w816570 : ∀ γ : SL(2, ℤ), pick (γ 1) 1 = γ 1 := by
    intro γ
    have h : ∃ γ' : SL(2, ℤ), γ' 1 = γ 1 := ⟨γ, rfl⟩
    simp only [pick, dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  refine ⟨{γ | pick (γ 1) = γ}, fun γ hγ γ' hγ' h => ?_, fun c d hcd => ?_⟩
  · calc γ = pick (γ 1) := hγ.symm
      _ = pick (γ' 1) := by rw [h]
      _ = γ' := hγ'
  · obtain ⟨γ₀, -, w730233⟩ := ModularGroup.bottom_row_surj (R := ℤ)
      (show ![c, d] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} by simpa using hcd)
    refine ⟨pick (γ₀ 1), ?_, ?_, ?_⟩
    · show pick (pick (γ₀ 1) 1) = pick (γ₀ 1)
      rw [w816570]
    · rw [w816570]
      simpa using congrFun w730233 0
    · rw [w816570]
      simpa using congrFun w730233 1

private theorem w453959 (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : w570503 g s ≤ w570503 g t :=
  lintegral_mono_set (Set.image_mono h)

private theorem w920583 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  obtain ⟨h1, h2⟩ := hτ
  have w588651 := τ.im_pos
  simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
  have w795422 : τ.re * τ.re ≤ 1 / 4 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg τ.re]
  nlinarith

theorem w661029 : w245246 := by
  classical
  intro w491196 w798342 M f hM
  obtain ⟨S, hS₁, hS₂⟩ := w282741
  have : Countable SL(2, ℤ) := @Subtype.countable _ (inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))) _
  have hf : ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
    intro γ hγ
    ext τ
    rw [ModularForm.SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ, zpow_neg, mul_comm,
      ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (denom_ne_zero _ _)), one_mul]
  have hcont : ∀ γ : SL(2, ℤ), Continuous ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) := fun γ =>
    ((CuspFormClass.holo f).slash 2 (γ : GL (Fin 2) ℝ)).continuous
  have hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ := by
    intro τ
    have w467158 : ModularGroup.T ∈ Gamma0 M := Gamma0_mem.2 (by simp [ModularGroup.T])
    rw [SlashInvariantForm.slash_action_eqn_SL'' f w467158]
    simp [denom, ModularGroup.coe_T]
  let A : Set ℍ := ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}
  let B : SL(2, ℤ) ⧸ Gamma0 M → ℕ × S → Set ℍ := fun σ p =>
    {τ' | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}
  let m : ℕ × S → ℝ≥0∞ := fun p => w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (p.2 : SL(2, ℤ)))
    (ModularGroup.fd ∩ {τ | ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ).im})
  have w071379 : MeasurableSet A :=
    w783013.inter (measurableSet_le continuous_im.measurable measurable_const)
  have w976435 : ∀ σ p, MeasurableSet (B σ p) := by
    intro σ p
    by_cases h : (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ
    · simpa [B, h] using w174402 (((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)) p.2
    · simp [B, h]
  have hσ : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M, (M.totient * (2 * M) : ℝ≥0∞) *
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) A ≤
      ∑' p : ℕ × S, if σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M)
        then m p else 0 := by
    intro σ
    refine (w844840 _ _ (fun p : ℕ × S => (f : ℍ → ℂ) ∣[(2 : ℤ)] (p.2 : SL(2, ℤ)))
      (fun p => hcont _) A (B σ) w071379 (w976435 σ) fun τ hτ => ?_).trans
      (ENNReal.tsum_le_tsum fun p => ?_)
    · exact w803042 hM f hf S hS₂ σ τ
        (fun c d => w491196 M τ c d hM (w920583 hτ.1) hτ.2)
    · by_cases h : σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M)
      · simp only [h, ↓reduceIte]
        exact w453959 _ fun τ hτ => ⟨hτ.1.1, hτ.2.2⟩
      · simp only [h, ↓reduceIte]
        have hempty : A ∩ B σ p = ∅ := by
          ext τ
          simp [B, Ne.symm h]
        rw [hempty]
        simp [w570503]
  calc (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
        w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})
      = ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, (M.totient * (2 * M) : ℝ≥0∞) *
        w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) A := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ∑' p : ℕ × S,
        if σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) then m p else 0 :=
      ENNReal.tsum_le_tsum hσ
    _ = ∑' p : ℕ × S, ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
        if σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) then m p else 0 :=
      ENNReal.tsum_comm
    _ = ∑' p : ℕ × S, m p := by
      congr 1
      ext p
      exact tsum_ite_eq _ _
    _ = ∑' (k : ℕ) (γ : S), m (k, γ) := ENNReal.tsum_prod'
    _ ≤ ∑' k : ℕ, 2 * w570503 f (v815277 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))) :=
      ENNReal.tsum_le_tsum fun k =>
        w798342 f (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)) S
          (CuspFormClass.holo f).continuous hT hS₁
    _ = 2 * ∑' k : ℕ, w570503 f (v815277 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))) :=
      ENNReal.tsum_mul_left

end w387988
