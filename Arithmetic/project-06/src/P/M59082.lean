module
public import P.M37826

@[expose] public section

namespace w387988

open Module NumberField IsDedekindDomain

theorem w887536 (hS : w512307) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (w420111 W))
    (h : w526576 W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have w307765 : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, w307765⟩
  have w573381 : v.valuation K (w420111 W) ≤ 1 := by
    have w706711 : ((⟨w420111 W, hj⟩ : 𝓞 K) : K) = w420111 W := rfl
    rw [← w706711]
    exact v.valuation_le_one (K := K) (⟨w420111 W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ w573381 h

end w387988
