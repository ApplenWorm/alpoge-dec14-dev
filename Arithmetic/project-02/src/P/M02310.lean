import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical

namespace w540232

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem w222179 {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : w165908 b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [v759039 V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem w577806 [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : w165908 b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ w657597.v115716 (v892529 K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : w657597.v115716 (v892529 K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [v892529, w657597.w546479 hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := w222179 (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have w846707 : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, w846707, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := w222179          (K := K) hb w846707 (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem w000013 {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -w553964 C + q * w553964 T + w553964 A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have w404670 : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [w553964] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem w083409 (w265582 : w606030) (hL : v696127 L t) [IsAlgClosed K] : w618655 L Ω (v892529 K t) := by
  refine w657597.w508209.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((w265582.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, w551961, hτ, hf⟩ := w577806 (t := t) hb
  have h1 := w222179 (K := K) hb w551961 (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem w674260 (k : w032377) (w265582 : w606030) (hL : v696127 L t) [IsAlgClosed K] (N : v445937 K) (c : w267866 L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : v114827 fun b => -w553964 (b.1 (c b)))
    (hN : ∀ b V, w165908 b.1 V → ∀ u, v893965 N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < v463997 fun b : w267866 L t => -w553964 (b.1 (c b))) : w618655 L Ω (N - q • v892529 K t) := by
  obtain ⟨hT, hTm, -⟩ := w265582.w607319 L Ω t hL
  have w544947 := k.w453110 hL
  have w097701 : v114827 fun b : w267866 L t => (q : ℝ) * w553964 (max 1 (b.1 t)) :=
    v114827.map₂ w544947.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : v114827 fun b : w267866 L t => -w553964 (b.1 (c b)) + (q : ℝ) * w553964 (max 1 (b.1 t)) :=
    v114827.map₂ w544947.both (· + ·) (by simp) hs w097701
  have hm : v463997 (fun b : w267866 L t => -w553964 (b.1 (c b)) + (q : ℝ) * w553964 (max 1 (b.1 t))) =
      (v463997 fun b : w267866 L t => -w553964 (b.1 (c b))) - q := by
    have h1 : v463997 (fun b : w267866 L t => -w553964 (b.1 (c b)) + (q : ℝ) * w553964 (max 1 (b.1 t))) =
        (v463997 fun b : w267866 L t => -w553964 (b.1 (c b))) + v463997 fun b : w267866 L t => (q : ℝ) * w553964 (max 1 (b.1 t)) :=
      w544947.w327158.add _ _ hs w097701
    have h2 : (v463997 fun b : w267866 L t => (q : ℝ) * w553964 (max 1 (b.1 t))) =
        (q : ℝ) * v463997 fun b : w267866 L t => w553964 (max 1 (b.1 t)) :=
      w544947.w327158.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := w265582.w404988 L Ω t hL _ hψ (by rw [hm]; linarith)
  refine w657597.w508209.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((w265582.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • v892529 K t) + (q.num.toNat : ℚ) • v892529 K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • v892529 K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have w240261 := congrArg (fun D => w657597.v115716 D V) hD
  simp only [w657597.w962835, w657597.w369150] at w240261
  obtain ⟨τ, w551961, hτ, hf⟩ := w577806 (t := t) hb
  obtain ⟨u, hu0, hu⟩ := w657597.w828199 N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ w657597.v115716 N V := by
    rw [← hu, v759039 V hu0]
    exact hN b V hb u (w657597.w023851.2 hu)
  have w688553 : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    w000013 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have w573381 := w222179 (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, w551961]) (by simpa only [map_mul, map_pow, hτ] using w688553)
  simp only [map_mul, map_pow, ← hf] at w573381
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * w657597.v115716 (v892529 K t) V ^ q.num.toNat ≤
      w657597.v115716 (N - q • v892529 K t) V ^ q.den * w657597.v115716 (v892529 K t) V ^ q.num.toNat := by
    rw [w240261]
    exact w573381.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← w657597.v036615 q.den_nz]
  have hX := pow_ne_zero q.num.toNat (w657597.w781220 (v892529 K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (w657597.v115716 (v892529 K t) V ^ q.num.toNat)⁻¹

end w540232

theorem w985125 : w785793 := by
  intro k w265582 _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (v892529 K t) := hH _ (w540232.w083409 w265582 hL)
  have key : ∀ q : ℚ, (q : ℝ) < (v463997 fun b : w267866 L t => -w553964 (b.1 (c b))) → (q : ℝ) * B H (v892529 K t) ≤ B H N := by
    intro q hq
    have := hH _ (w540232.w674260 k w265582 hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (v463997 fun b : w267866 L t => -w553964 (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end w439130.w893729.v024315
