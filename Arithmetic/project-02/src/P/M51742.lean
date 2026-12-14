import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w084062

theorem v879051 {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q] :
    ∃ γ, ∀ x : K, x ∈ Q → x ≠ 0 → ∃ n : ℕ, Q.valuation x = γ ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q
  refine ⟨Q.valuation (ϖ : K), fun x hx hx0 => ?_⟩
  have w713276 : (⟨x, hx⟩ : Q) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w713276 hϖ
  refine ⟨n, ?_⟩
  have hx' : x = ((u : Q) : K) * (ϖ : K) ^ n := by
    have := congrArg Subtype.val hu
    simpa using this
  rw [hx', map_mul, map_pow, Q.valuation_unit, one_mul]

theorem w124946 {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q]
    (τ z : K) (hτ : τ ∈ Q) (w551961 : τ ≠ 0) (hz : z ∉ Q) :
    ∃ p t : ℕ, 0 < p ∧ Q.valuation z ^ t = (Q.valuation τ ^ p)⁻¹ := by
  obtain ⟨γ, hγ⟩ := v879051 Q
  have w333658 : z ≠ 0 := by
    rintro rfl
    exact hz Q.zero_mem
  have hzi : z⁻¹ ∈ Q := (Q.mem_or_inv_mem z).resolve_left hz
  obtain ⟨a, ha⟩ := hγ z⁻¹ hzi (inv_ne_zero w333658)
  obtain ⟨b, hb⟩ := hγ τ hτ w551961
  rw [map_inv₀] at ha
  have hva : Q.valuation z = (γ ^ a)⁻¹ := by rw [← ha, inv_inv]
  refine ⟨a, b, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      apply hz
      rw [← Q.valuation_le_one_iff, hva, h, pow_zero, inv_one]
    · exact h
  · rw [hva, hb, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end w084062

theorem w084062 : w581228 := by
  intro hE w143018 w047115 hPl w313416 w793207 k K _ _ _ _ w498694 w653367 τ S hD hS
  have w005295 := hPl k K w498694
  have w701176 := w313416 k K w498694 w653367
  have w922674 : ∀ Q ∈ S, Q.valuation (τ Q) < 1 := fun Q hQ => ((hD.2 Q (hD.1 Q hQ)).2.2).2 hQ
  have w961853 : ∀ Q : ValuationSubring K, Over k Q → Q.valuation (τ Q) ≠ 0 :=
    fun Q hQ => (Valuation.ne_zero_iff _).2 (hD.2 Q hQ).1
  have hgt : ∀ Q ∈ S, ∀ e : ℕ, 0 < e → 1 < (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ e he
    have h0 : Q.valuation (τ Q) ^ e ≠ 0 := pow_ne_zero _ (w961853 Q (hD.1 Q hQ))
    rw [one_lt_inv₀ (zero_lt_iff.2 h0)]
    exact pow_lt_one₀ zero_le (w922674 Q hQ) he.ne'
  have w848656 : ∀ Q ∈ S, Q ≠ ⊤ := by
    rintro Q hQ rfl
    have h1 : (⊤ : ValuationSubring K).valuation (τ ⊤ ^ 1)⁻¹ ≤ 1 :=
      ((⊤ : ValuationSubring K).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
    rw [map_inv₀] at h1
    exact absurd h1 (not_le.2 (hgt ⊤ hQ 1 Nat.one_pos |>.trans_eq (by rw [map_pow])))
  have key : ∀ Q, ∃ (z : K) (p t : ℕ), Q ∈ S → 0 < p ∧ z ∉ Q ∧
      (∀ Q', Over k Q' → Q' ≠ Q → z ∈ Q') ∧
      Q.valuation z ^ t = (Q.valuation (τ Q) ^ p)⁻¹ := by
    intro Q
    by_cases hQ : Q ∈ S
    · have w522367 := hD.1 Q hQ
      obtain ⟨w551961, w979665, -⟩ := hD.2 Q w522367
      have := ((w005295.2.2.2 Q w522367).1 (w848656 Q hQ)).1
      obtain ⟨z, hz, hz'⟩ := w701176 Q w522367 (w848656 Q hQ)
      obtain ⟨p, t, hp, h⟩ := w084062.w124946 Q (τ Q) z w979665 w551961 hz
      exact ⟨z, p, t, fun _ => ⟨hp, hz, fun Q' hO w713276 => hz' Q' w713276 hO, h⟩⟩
    · exact ⟨0, 0, 0, fun h => (hQ h).elim⟩
  choose z p t w488233 using key
  classical
  set e := ∏ Q ∈ S, p Q with he
  have w022898 : 0 < e := Finset.prod_pos fun Q hQ => (w488233 Q hQ).1
  set n : ValuationSubring K → ℕ := fun Q => e / p Q * t Q with hn
  set y := ∑ Q ∈ S, z Q ^ n Q with hy
  have hyS : ∀ Q ∈ S, Q.valuation y = (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ
    obtain ⟨-, -, -, w573381⟩ := w488233 Q hQ
    have w815141 : Q.valuation (z Q ^ n Q) = (Q.valuation (τ Q) ^ e)⁻¹ := by
      rw [map_pow]
      show Q.valuation (z Q) ^ (e / p Q * t Q) = _
      rw [mul_comm, pow_mul, w573381, inv_pow, ← pow_mul,
        Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p hQ)]
    have w220781 : Q.valuation (∑ Q' ∈ S.erase Q, z Q' ^ n Q') ≤ 1 := by
      rw [Q.valuation_le_one_iff]
      exact sum_mem fun Q' hQ' => pow_mem ((w488233 Q' (Finset.mem_of_mem_erase hQ')).2.2.1 Q
        (hD.1 Q hQ) (Finset.ne_of_mem_erase hQ').symm) _
    rw [hy, ← Finset.add_sum_erase S _ hQ,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt w220781 (w815141 ▸ hgt Q hQ e w022898)), w815141]
  have w598112 : ∀ W : ValuationSubring K, Over k W → W ∉ S → y ∈ W := fun W hW w328628 =>
    sum_mem fun Q hQ => pow_mem ((w488233 Q hQ).2.2.1 W hW fun h => w328628 (h ▸ hQ)) _
  obtain ⟨Q₀, w686030⟩ := hS
  have hyT : Transcendental k y := by
    intro halg
    have hy0 : y ∈ Q₀ := (w005295.2.1 y).2 halg Q₀ (hD.1 Q₀ w686030)
    rw [← Q₀.valuation_le_one_iff, hyS Q₀ w686030] at hy0
    exact absurd hy0 (not_le.2 (hgt Q₀ w686030 e w022898))
  have w132740 := (w047115 k K w498694 y hyT).2.2.2.1
  have w924556 : ∀ m, w146028 k y m = v658004 k τ (e * m) := by
    intro m
    have hiff : ∀ f, f ∈ w146028 k y m ↔ ∀ Q, Over k Q → τ Q ^ (e * m) * f ∈ Q := by
      intro f
      rw [w132740]
      refine forall_congr' fun W => imp_congr_right fun hW => ?_
      rw [← W.valuation_le_one_iff, map_mul, map_pow]
      by_cases w328628 : W ∈ S
      · rw [hyS W w328628, max_eq_right (hgt W w328628 e w022898).le, inv_pow, ← pow_mul]
        have hpos : 0 < W.valuation (τ W) ^ (e * m) := zero_lt_iff.2 (pow_ne_zero _ (w961853 W hW))
        rw [show (W.valuation (τ W) ^ (e * m))⁻¹ = (W.valuation (τ W) ^ (e * m))⁻¹ * 1 from
          (mul_one _).symm, le_inv_mul_iff₀ hpos]
      · have hle : W.valuation y ≤ 1 := (W.valuation_le_one_iff _).2 (w598112 W hW w328628)
        have hτ1 : W.valuation (τ W) = 1 := by
          obtain ⟨-, w727537, w987937⟩ := hD.2 W hW
          exact le_antisymm ((W.valuation_le_one_iff _).2 w727537)
            (not_lt.1 fun h => w328628 (w987937.1 h))
        rw [max_eq_left hle, hτ1, one_pow, one_pow, one_mul]
    apply le_antisymm
    · intro f hf
      exact Submodule.subset_span ((hiff f).1 hf)
    · rw [v658004, Submodule.span_le]
      intro f hf
      exact (hiff f).2 hf
  obtain ⟨c₁, hc₁⟩ := w793207 k K w498694
  have hfin := (w143018 k K w498694).1 y hyT
  obtain ⟨c₂, hc₂⟩ := hE.slope k K y hyT hfin
  refine ⟨e, y, w022898, hyT, ?_, w924556⟩
  by_contra hlt
  rw [not_le] at hlt
  set N := Module.finrank (IntermediateField.adjoin k {y}) K
  set D := ∑ Q ∈ S, w479348 k Q (τ Q)
  set m := c₁ + c₂.toNat + 1 with hm
  have hA := (abs_le.1 (hc₂ m)).1
  have hB := (hc₁ τ S (e * m) hD).2
  rw [← w924556 m] at hB
  have hC : (e * D + 1 : ℤ) ≤ N := by exact_mod_cast hlt
  have hB' : (Module.finrank k (w146028 k y m) : ℤ) ≤ c₁ + (e * m : ℕ) * D := by
    exact_mod_cast hB
  have hc : c₂ ≤ (c₂.toNat : ℤ) := Int.self_le_toNat c₂
  have hm' : (m : ℤ) = c₁ + c₂.toNat + 1 := by rw [hm]; push_cast; ring
  have hmN : (m : ℤ) * (e * D + 1) ≤ m * N := mul_le_mul_of_nonneg_left hC (by positivity)
  push_cast at hB' hA
  nlinarith

end w439130.w285463
