module
public import P.M88599
public import P.M28911

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma w277442 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : w891620 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have w588651 := congrArg Complex.im h0
    have w795422 := congrArg Complex.re h0
    simp at w588651 w795422
    have hc : g 1 0 = 0 := by
      rcases w588651 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using w795422
    have w557112 := g.2
    rw [Matrix.det_fin_two] at w557112
    simp [hc, hd] at w557112
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma w111848 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (h : w891620 X τ₁ τ₂) (k : ℤ)
    (w557112 : 0 < (k • X).det) : w891620 (k • X) τ₁ τ₂ := by
  refine ⟨w557112, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

private lemma w181888 {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : w891620 X₀ τ₁ τ₂)
    (hk : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 3 → w109447 ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ ∧ ∀ X ∈ s,
      w109447 ψ X ∧ w891620 X τ₁ τ₂ ∧ -X ∉ s := by
  set n := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊
  have w999132 : ∀ k ∈ Finset.Icc 1 n, w109447 ψ ((k : ℤ) • X₀) := by
    intro k w058584
    rw [Finset.mem_Icc] at w058584
    exact hk k w058584.1 (le_trans (Nat.cast_le.2 w058584.2) (Nat.floor_le (by positivity)))
  have w966046 : ∀ k ∈ Finset.Icc 1 n, X₀ ≠ 0 := by
    intro k hk h0
    exact (w999132 k hk).1 (by simp [h0])
  refine ⟨(Finset.Icc 1 n).image fun k : ℕ => (k : ℤ) • X₀, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro k hk k' _ e
    have := smul_left_injective ℤ (w966046 k hk) e
    exact_mod_cast this
  · intro X hXs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hXs
    refine ⟨w999132 k hk, w111848 hX _ (w999132 k hk).2.1, ?_⟩
    intro hm
    obtain ⟨k', hk', e⟩ := Finset.mem_image.1 hm
    have hsum : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, e, neg_add_cancel]
    rcases smul_eq_zero.1 hsum with h | h
    · rw [Finset.mem_Icc] at hk
      omega
    · exact w966046 k hk h

end Helpers

theorem w791641 (w627371 : w782678) (w177048 : w944028)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (c : ℕ) {g₁ g₂ U₁ U₂ : SL(2, ℤ)}
    (hU₁ : U₁ • w130661 c = w130661 c) (hU₂ : U₂ • w130661 c = w130661 c)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hM : ∀ s : ZMod p, (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1)
    (w119278 : v463674 ψ ((g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) ((g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p)))
    (hg : ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) = (g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ ∨ g₁ = g₂) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ ∧ ∀ X ∈ s,
      w109447 ψ X ∧ w891620 X (g₁ • w130661 c) (g₂ • w130661 c) ∧ -X ∉ s := by
  have w431311 : (3 * ((1 : ℕ) : ℝ)) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_one, mul_one]
    have w592849 : (81 : ℝ) < p := by exact_mod_cast (by omega : 81 < p)
    calc (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by norm_num) w592849 (by norm_num)
  have hfix : ∀ g U : SL(2, ℤ), U • w130661 c = w130661 c →
      w891620 (g * U * g⁻¹).1 (g • w130661 c) (g • w130661 c) := fun g U hU =>
    w277442 _ (by rw [mul_smul, mul_smul, inv_smul_smul, hU])
  have w557112 : ∀ g U : SL(2, ℤ), (g * U * g⁻¹).1.det = ((1 : ℕ) : ℤ) := fun g U => by
    rw [Nat.cast_one]
    exact Matrix.SpecialLinearGroup.det_coe _
  have w428092 : ∀ s : ℤ, (s • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) =
      (s : ZMod p) • 1 := by
    intro s
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have w534814 : ∀ s : ℤ, (g₁ * U₁ * g₁⁻¹).1 ≠ s • 1 := by
    intro s hs
    apply hM s
    rw [hs, w428092]
  have hdψ : IsUnit ψ.det := isUnit_iff_ne_zero.2 hψ
  by_cases h1 : ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) =
      (g₂ * U₂ * g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ
  ·
    have w306726 : ∀ s : ℤ, (g₂ * U₂ * g₂⁻¹).1 ≠ s • 1 := by
      intro s hs
      apply hM s
      rw [hs, w428092, Matrix.smul_mul, Matrix.one_mul] at h1
      calc (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)
          = ψ⁻¹ * (ψ * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdψ, Matrix.one_mul]
        _ = (s : ZMod p) • 1 := by rw [h1, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdψ]
    obtain ⟨X₀, w640087, hk⟩ := w627371 p 1 w431311 _ _ (w557112 g₁ U₁) (w557112 g₂ U₂) w534814 w306726 _ _
      (hfix g₁ U₁ hU₁) (hfix g₂ U₂ hU₂) ψ hψ h1
    exact w181888 w640087 fun k w510383 w186242 =>
      hk k w510383 (by rwa [Nat.cast_one, mul_one])
  ·
    obtain ⟨w432643, c', hc'⟩ := w119278.resolve_left h1
    obtain rfl := hg.resolve_left h1
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    set T := (2 : ZMod p) • ψ - ψ.trace • 1 with hT
    have w101686 : ψ = ((2 : ZMod p)⁻¹ * ψ.trace) • 1 + (2 : ZMod p)⁻¹ • T := by
      rw [hT, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul]
      abel
    have hc1 : c' ≠ 1 := by
      rintro rfl
      apply h1
      rw [← w432643, w101686, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hc', one_smul]
    have w592256 : ((2 : ZMod p)⁻¹ • T).trace = 0 := by
      rw [hT]
      simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      push_cast
      ring
    have w513829 : (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p) * ((2 : ZMod p)⁻¹ • T) =
        c' • ((2 : ZMod p)⁻¹ • T * (g₁ * U₁ * g₁⁻¹).1.map ((↑) : ℤ → ZMod p)) := by
      rw [Matrix.mul_smul, hc', Matrix.smul_mul, smul_comm]
    obtain ⟨w640087, hk⟩ := w177048 p 1 w431311 _ (w557112 g₁ U₁) w534814 _ (hfix g₁ U₁ hU₁) _ c' w592256 hc1 w513829
      ((2 : ZMod p)⁻¹ * ψ.trace)
    refine w181888 w640087 fun k w510383 w186242 => ?_
    have := hk k w510383 (by rwa [Nat.cast_one, mul_one])
    rwa [← w101686] at this

end w387988
