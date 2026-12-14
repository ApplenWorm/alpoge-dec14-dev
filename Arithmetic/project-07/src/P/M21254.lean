module

public import P.M32260
public import P.M86625
public import P.M59679
public import P.M45965
public import P.M71293
public import P.M48951
public import P.M20169
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace w114769

private lemma w143008 {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma w795321 {D x y L : ℤ} (hD : 0 < D) (w826080 : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [w826080]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem w737014 {p : ℕ} (hp : p.Prime) {l : ℕ}
    (w159769 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : w891620 A₁ τ₁ τ₁) (hτ₂ : w891620 A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (w920820 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, w891620 X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → w109447 ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have w633280 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have w992133 : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ w159769 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have w777486 : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have w523831 : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast w992133
  have w040100 : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have w856282 : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have w015501 : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (w600911 hs₁ hτ₁).2
  have hd₂ := (w600911 hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have w592256 : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [w920820, e2] at e1
    have w245098 : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp w245098
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, w461203⟩ := w783623 hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, w073343⟩ := w783623 hs₂ hτ₂
  obtain ⟨B₁, w366865⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, w718806⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, w249129⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, w873795⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← w366865, ← w249129] at hB₁
  rw [← w366865] at hc₁ w461203
  rw [← w718806, ← w873795] at hB₂
  rw [← w718806] at hc₂ w073343
  rw [hA₁] at w461203
  rw [hA₂] at w073343
  have w624625 : B₁.det = l := by
    rw [w366865, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have w482826 : B₂.det = l := by
    rw [w718806, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have w626095 : B₁.trace = A₁.trace := by
    rw [w366865, Matrix.trace_mul_cycle, w026613, Matrix.one_mul]
  have w757787 : B₂.trace = A₂.trace := by
    rw [w718806, Matrix.trace_mul_cycle, w026613, Matrix.one_mul]
  have hG₁ : w891620 (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [w249129]
    exact w783083 g₁ τ₁
  have hH₂ : w891620 ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [w873795]
    have h := w783083 g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have w049378 : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, w891620 Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, w891620 Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      w459677 g₁ g₂ (by rw [w366865] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact w891620.mul hH₂ (w891620.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, w891620 B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have w133169 : B₁.trace = B₂.trace := w626095.trans (w592256.trans w757787.symm)
  have w449718 : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := w133169
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have w591501 : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := w624625.trans w482826.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have w728137 : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * w449718 - w591501
  rcases mul_eq_zero.mp w728137 with h | h
  ·
    have w000881 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', w009728, w234005, w057416⟩ :=
      w222581 (w624625.trans w482826.symm) w133169 w000881 hc₁
    obtain ⟨Y, w299347, w359842, w251464⟩ := w049378 (M := A₂) w234005 (by rw [← w718806]; exact w009728)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [w251464]
      exact w795321 w234005.1 w057416 w461203 w073343
    obtain ⟨X₀, w884671, ⟨c, -, hc⟩, w780683⟩ :=
      w049472 hp w015501 hA₁ hd₁ hτ₁ w299347 h3 w359842 hψ w920820
    exact ⟨X₀, w884671, fun k w578897 hk =>
      w801030 hp hl w578897 (w777486 k hk) w884671.1 (Or.inr ⟨⟨c, hc⟩, w780683⟩)⟩
  ·
    have w000881 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have w142861 : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, w624625, w482826]
      norm_num
    have w089234 : B₁.trace = B₂.adjugate.trace := by
      rw [w133169, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', w009728, w234005, w057416⟩ := w222581 w142861 w089234 w000881 hc₁
    obtain ⟨Y, w299347, w359842, w251464⟩ := w049378 (M := A₂.adjugate) w234005
      (by rw [← w020285, ← w718806]; exact w009728)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [w251464]
      refine w795321 w234005.1 w057416 w461203 ?_
      simpa [Matrix.adjugate_fin_two] using w073343
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := w143008 (by norm_num) (by linarith)
      exact_mod_cast this
    have w039596 : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix w359842
      rw [map_mul, map_mul, RingHom.map_adjugate, w728259] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [w854953]
      have w263493 : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have w674389 : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [w263493, w674389, hA₂]
      have := w143008 (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have w118788 := Matrix.w332136 h2 hψ w920820 w039596 hB
    exact ⟨Y, w299347, fun k w578897 hk =>
      w801030 hp hl w578897 (w777486 k hk) w299347.1 (Or.inl ⟨w118788, h3⟩)⟩

end w114769
