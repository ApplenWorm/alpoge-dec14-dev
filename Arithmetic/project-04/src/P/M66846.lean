import P.M99617
import P.M61751
import P.M63265

open KaehlerDifferential

namespace w439130.w733592.w701558

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem w461708 (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    w628129 k w ∈ v922057 k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, w551785, w070237⟩ := w736489 (k := k) (K := K) O hk
  have w965683 : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : w628129 k θ ∈ v922057 k O (Set.range (algebraMap K E)) := w917936 O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (w551785 σ hσ)
    · exact Or.inr (w070237 σ hσ)
  have h2 : w628129 k (θ * w) ∈ v922057 k O (Set.range (algebraMap K E)) :=
    w917936 O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, w551785 σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (w070237 σ hσ) (hconj σ)
  have e : w628129 k w = w628129 k (θ * w) - w628129 k θ := by rw [w001718 w965683 hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem w837215 (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    w628129 k y ∈ v922057 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := w083346 (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have w039680 := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have w619246 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : w628129 k (y - c)⁻¹ ∈ v922057 k O (Set.range (algebraMap K E)) :=
    w461708 hk hs (fun σ hσ => by rw [w619246, hfix σ hσ]) fun σ => by
      rw [w619246]
      exact (w039680 σ).2.1
  have h2 : w628129 k ((y - c)⁻¹ * y) ∈ v922057 k O (Set.range (algebraMap K E)) :=
    w461708 hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, w619246, hfix σ hσ]) fun σ => by
      rw [map_mul, w619246, mul_comm]
      exact (w039680 σ).2.2.1
  have e : w628129 k y = w628129 k ((y - c)⁻¹ * y) - w628129 k (y - c)⁻¹ := by rw [w001718 hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end w439130.w733592.w701558

namespace w439130.w733592

open w701558

theorem w076279 : w312072 := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [w628129]
  obtain ⟨e, a, b, he, ha, hb, w573381⟩ := w183267 (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with w032782
  have hw : O.valuation w = 1 := by rw [w032782, map_div₀, w573381, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have w189360 : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [w032782, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have w959680 := w837215 hk hw w189360
  have w728137 : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [w032782]
    field_simp
  have hsum : w628129 k (algebraMap K E b) + e • w628129 k y = w628129 k (algebraMap K E a) + w628129 k w := by
    rw [← w372639 hy0, ← w001718 hb' (pow_ne_zero e hy0), w728137, w001718 ha' hw0]
  have hmem : e • w628129 k y ∈ v922057 k O (Set.range (algebraMap K E)) := by
    have e2 : e • w628129 k y = w628129 k (algebraMap K E a) + w628129 k w - w628129 k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (w501203 ⟨a, rfl⟩) w959680) (w501203 ⟨b, rfl⟩)
  have w806057 := v827835 (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [w806057]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, w806057, inv_one])
  have w694113 : w628129 k y = (e : E)⁻¹ • (e • w628129 k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [w694113]
  exact w042818 hinv hmem

end w439130.w733592
