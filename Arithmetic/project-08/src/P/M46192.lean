module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473


private theorem w737527 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (w : FinitePlace K) :
    ∃ (W : FinitePlace L) (n : ℕ), n ≠ 0 ∧ ∀ z : K, W (algebraMap K L z) = w z ^ n := by
  obtain ⟨P, w022361, hP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.maximalIdeal.asIdeal
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot P
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, w022361.isPrime, hP0⟩
  have hQ : Q.asIdeal.LiesOver w.maximalIdeal.asIdeal := hP
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm Q,
    Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K),
    (mul_pos (Q.asIdeal.ramificationIdx_pos (𝓞 K)) (Q.asIdeal.inertiaDeg_pos (𝓞 K))).ne', fun z => ?_⟩
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal Q z]
  congr 1
  exact congrArg (fun v : FinitePlace K => v z) (FinitePlace.mk_maximalIdeal w)

theorem w424381 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (w : FinitePlace K) : ∃ W : FinitePlace L, ∀ z : K, W (algebraMap K L z) ≤ 1 ↔ w z ≤ 1 := by
  obtain ⟨W, n, hn, hW⟩ := w737527 (L := L) w
  exact ⟨W, fun z => by rw [hW, pow_le_one_iff_of_nonneg (apply_nonneg w z) hn]⟩

theorem w433423 {F : Type} [Field F] [NumberField F] (K : IntermediateField ℚ F) {a b c x u : F}
    (h : w113246 a b c x) {a' b' c' x' : K} (ha : (a' : F) = u ^ 4 * a) (hb : (b' : F) = u ^ 6 * b)
    (hc : (c' : F) = c) (hx : (x' : F) = u ^ 2 * x) (w : FinitePlace K) (w911673 : w 6 = 1) (hc' : w c' = 1)
    (ha' : w a' ≤ 1) (hb' : w b' ≤ 1) (hΔ : w (4 * a' ^ 3 + 27 * b' ^ 2) = 1) : w x' ≤ 1 := by
  obtain ⟨W, n, hn, hW⟩ := w737527 (L := F) w
  have hW' : ∀ z : K, W (z : F) = w z ^ n := hW
  have key := h W u
  rw [← hc, ← ha, ← hb, ← hx] at key
  have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
    map_ofNat (algebraMap K F) m
  have w727708 : (6 : F) = ((6 : K) : F) := (hnum 6).symm
  have w534402 : u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) = ((4 * a' ^ 3 + 27 * b' ^ 2 : K) : F) := by
    push_cast; rw [hnum, hnum, ha, hb]; ring
  rw [w727708, hW', w911673, one_pow, hW', hc', one_pow, hW', hW', w534402, hW', hΔ, one_pow, hW'] at key
  exact (pow_le_one_iff_of_nonneg (apply_nonneg w x') hn).mp
    (key rfl rfl (pow_le_one₀ (apply_nonneg w a') ha') (pow_le_one₀ (apply_nonneg w b') hb') rfl)

end w387988.Integral
