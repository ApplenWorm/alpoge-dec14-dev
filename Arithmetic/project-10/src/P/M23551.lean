module
public import P.M62899

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w522048 : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  refine measurableEmbedding_coe.measurableSet_image.mpr (IsClosed.measurableSet ?_)
  exact (isClosed_le continuous_const (Complex.continuous_normSq.comp continuous_coe)).inter
    (isClosed_le (continuous_abs.comp continuous_re) continuous_const)

private lemma w608968 (c : ℕ) :
    ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 = ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp [Complex.norm_real, abs_of_pos pi_pos]
  ring

theorem w022399 (hE : w179665) (hA : w040984) {M : ℕ}
    (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0)
    (hf : w669086 f a) (σ : SL(2, ℤ)) :
    AEMeasurable (fun w : ℂ => (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * w924160 a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)) ∧
    ∫⁻ w : ℂ, (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * w924160 a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞) =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) ModularGroup.fd := by
  set F : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with hF
  set g : ℂ → ℂ := fun z => (c : ℂ) * w924160 a (σ • ofComplex z) with hg
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsU : ((↑) : ℍ → ℂ) '' ModularGroup.fd ⊆ U := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  have w197245 : ∀ z ∈ U, HasDerivAt g ((c : ℂ) * (2 * π * Complex.I * F (ofComplex z))) z := by
    intro z hz
    have h := (hE M f a hM hf).2.1 σ (ofComplex z)
    rw [ofComplex_apply_of_im_pos hz] at h ⊢
    exact h.const_mul (c : ℂ)
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (w197245 z hz).differentiableAt.differentiableWithinAt
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have w854758 : {z ∈ U | deriv g z = 0}.Countable := by
    refine (w724493 f ha hf σ).mono ?_
    rintro z ⟨hz, w333658⟩
    refine ⟨hz, ?_⟩
    rw [(w197245 z hz).deriv] at w333658
    simpa [hc0, pi_ne_zero, Complex.I_ne_zero] using w333658
  obtain ⟨h1, h2⟩ := hA g U _ hUo hdiff hsU w522048 w854758
  refine ⟨h1, h2.trans ?_⟩
  have w167635 : ∀ z ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fd, ‖deriv g z‖ₑ ^ 2 =
      ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 * ‖F (ofComplex z)‖ₑ ^ 2 := by
    intro z hz
    rw [(w197245 z (hsU hz)).deriv, ← mul_pow, ← enorm_mul]
    congr 2
    ring
  rw [setLIntegral_congr_fun w522048 w167635,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top), w608968]
  rfl

end w387988
