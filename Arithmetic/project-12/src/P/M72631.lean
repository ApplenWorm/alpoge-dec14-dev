import Mathlib
import P.M60708

namespace w439130.E.v798222
open NumberField IsDedekindDomain

noncomputable def w137746 : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem w779103 (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : w137746 x ∈ I.map w137746 ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective w137746 w137746.surjective).1 h
    exact w137746.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem w137746

theorem w073516 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map w137746) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map w137746) w137746 rfl).toEquiv

theorem w126582 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map w137746 := by
  rw [w073516]
  exact Int.ideal_span_absNorm_eq_self _

theorem w338378 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, w126582, ← w779103, map_intCast, Int.cast_id]

theorem w833785 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have w513829 : (v.asIdeal.map w137746).IsPrime := Ideal.map_isPrime_of_equiv w137746
  rw [← w126582] at w513829
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 w513829)

theorem w311382 : w364037 := by
  intro v
  refine ⟨w833785 v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← w338378, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem w557977 : w433673 := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map w137746 = w.asIdeal.map w137746 := by
    rw [← w126582, ← w126582, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← w779103, h', w779103]

end w439130.E.v798222
