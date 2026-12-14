module
public import Q.M28478
public import Q.M28248
public import Q.M54146

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

theorem w137133 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, w633124 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → w821299 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ w821299 w D H ∧
        ∀ τ, w279396 rk τ → w469112 T τ → w423888 w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact w821299.C 0 1, fun τ _ _ w112245 => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at w112245
    have := w112245 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, w731726⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, w004413, w843850, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : w821299 w N P₁ := hN.v873494 hP (dvd_mul_left P₁ U)
    have hl₁ := w023605 hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, w314142, hQl, hQ⟩ := w613539 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, w428503, w266954, hs', hN', w691849⟩ :=
      elim hT.w030100 hT.w165958 hP₁ hPQ hl₁ hQl hN₁ w314142 (by omega) hM'
    obtain ⟨H₁, hH₁, w897125, w141850⟩ := w731726 hT R N' s' hR w428503 w266954 hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero w004413 hH₁, w843850.mul w897125, fun τ hτ hc w112245 => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have w466812 := w423888.v058612 (by rwa [map_mul] at w112245) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [w141850 τ hτ hc (w691849 τ hτ (w466812.mono (Nat.sub_le _ _)) (hQ τ hc s w466812)), mul_zero]
end w548559
