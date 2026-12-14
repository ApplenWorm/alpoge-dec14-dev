import Mathlib

noncomputable section
namespace w439130.w893729.w052580.w612365
open scoped ENNReal NNReal

variable {n : ℕ}

lemma w004440 (γ : Fin n → Fin n → ℂ) : ‖(Matrix.of γ).det‖ ≤ n.factorial * ∏ k, ‖γ k‖ := by
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  calc ‖∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ k, ‖γ k‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ (σ i) i‖ = ∏ i, ‖γ (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
        rw [h1]
        calc ∏ i, ‖γ (σ i) i‖ ≤ ∏ i, ‖γ (σ i)‖ := by
              exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (γ (σ i)) i)
          _ = ∏ k, ‖γ k‖ := Equiv.prod_comp σ (fun k => ‖γ k‖)
    _ = n.factorial * ∏ k, ‖γ k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma w190343 (γ : Fin n → Fin n → ℂ) : ‖(Matrix.of γ).det‖ₑ ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (w004440 γ)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)] at h
  simpa [ofReal_norm] using h

def w857491 (m : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞) (c : Fin n → ℂ) : ℝ≥0∞ := N c ^ (m / 2 : ℝ)

lemma w891010 (m : ℕ) (hm : 0 < m) : (2 / m : ℝ) * (m / 2 : ℝ) = 1 := by
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

lemma w679642 (m : ℕ) (hm : 0 < m) (N : (Fin n → ℂ) → ℝ≥0∞)
    (w239453 : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c) (a : ℂ) (c : Fin n → ℂ) :
    w857491 m N (a • c) = ‖a‖ₑ * w857491 m N c := by
  unfold w857491
  rw [w239453, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, w891010 m hm, ENNReal.rpow_one]

lemma w082909 (m : ℕ) (hm : 0 < m) (N : (Fin n → ℂ) → ℝ≥0∞) (c : Fin n → ℂ) :
    w857491 m N c ^ (2 / m : ℝ) = N c := by
  unfold w857491
  rw [← ENNReal.rpow_mul, mul_comm, w891010 m hm, ENNReal.rpow_one]

lemma w516635 {m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞} {c : Fin n → ℂ} (h : N c ≤ 1) : w857491 m N c ≤ 1 :=
  ENNReal.rpow_le_one h (by positivity)

lemma w147775 (m : ℕ) {N : (Fin n → ℂ) → ℝ≥0∞} (h : Continuous N) : Continuous (w857491 m N) :=
  (ENNReal.continuous_rpow_const (y := (m / 2 : ℝ))).comp h

lemma w246584 (f : (Fin n → ℂ) → ℝ≥0∞) (hc : Continuous f) (hpos : ∀ c ≠ 0, 0 < f c)
    (w239453 : ∀ (a : ℂ) c, f (a • c) = ‖a‖ₑ * f c) : ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ c, κ * ‖c‖ₑ ≤ f c := by
  rcases (Metric.sphere (0 : Fin n → ℂ) 1).eq_empty_or_nonempty with he | w713276
  · refine ⟨1, one_pos, fun c => ?_⟩
    have hc0 : c = 0 := by
      by_contra h
      have : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        simp [norm_smul, h]
      rw [he] at this; exact this
    simp [hc0]
  · obtain ⟨u, hu, w159613⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn w713276 hc.continuousOn
    have hu0 : u ≠ 0 := by
      intro h; simp [h] at hu
    refine ⟨f u, hpos u hu0, fun c => ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0]
    have w621878 : (‖c‖ : ℂ) ≠ 0 := by simpa using hc0
    have hmem : ((‖c‖ : ℂ)⁻¹) • c ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
      simp [norm_smul, hc0]
    have h1 : f u ≤ f (((‖c‖ : ℂ)⁻¹) • c) := w159613 hmem
    have hnorm : ‖(‖c‖ : ℂ)‖ₑ = ‖c‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      simp
    have e : c = (‖c‖ : ℂ) • (((‖c‖ : ℂ)⁻¹) • c) := by rw [smul_smul, mul_inv_cancel₀ w621878, one_smul]
    have h2 : f c = ‖c‖ₑ * f (((‖c‖ : ℂ)⁻¹) • c) := by
      rw [← hnorm, ← w239453]; exact congrArg f e
    rw [h2, mul_comm]
    gcongr

lemma w481561 {L : Type} [Field L] (τ : L →+* ℂ) (hi : ∃ i : L, i ^ 2 = -1) :
    Dense (Set.range τ) := by
  obtain ⟨i, hi⟩ := hi
  have hτ : τ i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  obtain ⟨J, w513829⟩ : ∃ J : L, τ J = Complex.I := by
    have h0 : (τ i - Complex.I) * (τ i + Complex.I) = 0 := by
      linear_combination hτ - Complex.I_sq
    rcases mul_eq_zero.1 h0 with h | h
    · exact ⟨i, sub_eq_zero.1 h⟩
    · exact ⟨-i, by rw [map_neg]; linear_combination -h⟩
  have hd : DenseRange (fun p : ℚ × ℚ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h2 : DenseRange (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) :=
      Complex.equivRealProdCLM.symm.surjective.denseRange
    have h3 := h2.comp h1 Complex.equivRealProdCLM.symm.continuous
    convert h3 using 1
    funext p
    apply Complex.ext <;> simp
  refine Dense.mono ?_ hd
  rintro _ ⟨p, rfl⟩
  exact ⟨(p.1 : L) + (p.2 : L) * J, by simp [w513829]⟩

lemma w992265 {L : Type} [Field L] (τ : L →+* ℂ) (hi : ∃ i : L, i ^ 2 = -1) :
    Dense {x : Fin n → Fin n → ℂ | ∀ k j, x k j ∈ Set.range τ} := by
  have h := w481561 τ hi
  have e : {x : Fin n → Fin n → ℂ | ∀ k j, x k j ∈ Set.range τ} =
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.range τ := by
    ext x; simp [Set.mem_pi]
  rw [e]
  exact dense_pi _ fun _ _ => dense_pi _ fun _ _ => h

end w439130.w893729.w052580.w612365
