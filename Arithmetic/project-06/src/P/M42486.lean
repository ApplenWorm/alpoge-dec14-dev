import P.M07727

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem w262190 (P : Nat.Primes) (τ : 𝓞 𝔽 →+* v608917 P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.v163401 ⟨P, τ⟩) ^ 2 := by
  intro hP
  have w428092 : (RingHom.ker (Pair.v163401 ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : v608917 P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, v608917.w356221]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : v608917 P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono w428092 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : v608917 P).coeff 0 = 0 :=
    (v608917.w356221 P _).mp (Ideal.mem_span_singleton_self _)
  have w713276 : ((P : ℕ) : v608917 P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have w313712 : ((P : ℕ) : v608917 P) * w = 1 := by
    refine (mul_left_cancel₀ w713276 ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (v608917.w771254 P _).mp (IsUnit.of_mul_eq_one _ w313712) hz

end w439130.w906888
