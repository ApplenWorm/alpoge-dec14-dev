module

public import P.M88427

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module Height w960567

theorem w610916 : w764036 := by
  intro M₁ C₁ D w230289 hT hA hB g n
  obtain ⟨hM₁, w137398⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have w376869 : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX w926297 w354342
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, w114902, hfac, w660186⟩ :=
    hA g M hM w376869 d K X S σ U t u hK hX w926297 w354342
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, w114902, hfac, ?_⟩
  have hθ := w137398 M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK w114902 S w660186
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w313712 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set w825489 : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with w364377
  have w839977 : w825489 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), w825489 k := by
    have b : w825489 (finrank ℚ L) / finrank ℚ L ≤ w825489 (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) w313712
    have c : w825489 (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), w825489 k :=
      Finset.single_le_sum (f := w825489) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le w114902))
    linarith
  have w112245 : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have w425588 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        w825489 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [w364377] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc w112245
  unfold w849954
  simp only [w364377] at w839977 w425588
  nlinarith

end w439130.w611278
