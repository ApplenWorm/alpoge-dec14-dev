import P.M63155
import P.M30073

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

private theorem w518555 (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have w024954 : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have w376869 : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have w894543 : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 w024954
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem w536187 {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (w440145 : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (w348618 : D ≤ a * N ^ 2) (w595136 : 0 ≤ N) (w146387 : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (w441559 : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have w727569 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have w706330 : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right w348618 w440145
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have w314142 : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans w348618
  have w007448 : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have w728137 : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN w440145
  rw [hBe] at he1 w441559
  linarith

theorem w709700 : w669113 w826041 := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := w818123 G (derivative G) with hR
  have hRh : R.IsHomogeneous D := w073477 hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    w987618 hΛ hG.form hs
  have w256924 : v163401 (w569867 G) (derivative (w569867 G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (w190940 _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with w367731
  have w515544 : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [w256924]
    have := w639538 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have w739088 : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [w256924]
    have := w639538 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← w367731, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) w515544) w739088, ?_, ?_⟩
  ·
    have w333658 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.w373745
    have w440145 : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans w333658
    have w254759 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [w782200, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left w537019, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact w333658
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := w834064 hRh hB ![0, 1] w254759
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      w834064 hRh hB ![z 0, z 2] hxz
    have w456038 := w652308 (z 0 * m₀ * r1) r2
    have w475049 := w652308 (z 0 * m₀) r1
    have w303567 := w652308 (z 0) m₀
    have w348618 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (w826041 a N : ℝ) := by
      have := w518555 a N
      rw [hQ, show w826041 a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have w146387 : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact w536187 hΛ w440145 (Nat.cast_nonneg D) w348618 (Nat.cast_nonneg N) w146387 hK w333658 hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (v608917 p) := (w933866 : v608917 p →+* w080701.w702044 p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have w991243 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have w780697 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have w713276 : ∀ u : 𝓞 F, IsUnit (σ u) → w933866 (σ u) ≠ 0 := fun u hu' => (hu'.map w933866).ne_zero
    have w418967 : v163401 (w200149 σ G) (derivative (w200149 σ G)) = MvPolynomial.map (w933866.comp σ) R := by
      have he : w200149 σ G = G.map (MvPolynomial.map (w933866.comp σ)) := by
        rw [w200149, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (w190940 _ _ _ G _ hG.form.monic).symm
    refine ⟨w429677 hG.form σ, ?_, ?_, w713276 _ u1, w713276 _ w780697⟩
    · rw [w418967]
      have := w639538 (w933866.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact w713276 r1 w991243
    · rw [w418967]
      intro h0
      exact w713276 r2 u4 ((w639538 (w933866.comp σ) R (z 0) (z 2)).trans h0)

end w439130.w906888
