module
public import P.M27534

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module UniqueFactorizationMonoid

private lemma w307270 {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma w305665 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem w325658 : w962380 := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with w836095
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have w088994 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors w088994 hX, Multiset.le_iff_count]
  intro P
  by_cases w224487 : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem w224487]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P w224487
  have hPirr : Irreducible P := hPprime.irreducible
  have w407867 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors w224487
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have w053107 : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors w224487
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot w407867
  have w945463 : w ∈ S := by
    by_contra w945463
    exact dvd_differentIdeal_iff.mp w053107 (hS w inferInstance hw w945463 P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have w428092 : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have w143865 : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr w143865
  have w459924 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (w307270 w459924 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [w307270 w459924 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := w428092 _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (w307270 hPirr hY m).mpr le_rfl
  have w304552 : ¬ P ^ (m + 1) ∣ Y := by
    rw [w307270 hPirr hY]
    omega
  have hnd := hloc F L P w407867 (c + 1) m hnj hm1 w304552
  rw [w307270 hPirr w088994] at hnd
  have w477261 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, w836095, w477261]
    exact mul_dvd_mul (w305665 f hc)
      (w305665 f (Finset.dvd_prod_of_mem _ w945463))
  have w290392 := (w307270 hPirr hX m).mp (hm1.trans hYX)
  omega

end w439130.w611278
