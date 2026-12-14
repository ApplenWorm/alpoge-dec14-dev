import P.M67198

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

private lemma v608917.w983281 (P : Nat.Primes) {x : v608917 P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : v608917 P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem v608917.w356221 (P : Nat.Primes) (x : v608917 P) :
    x ∈ Ideal.span {((P : ℕ) : v608917 P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (v608917.w983281 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : v608917 P), mul_assoc]
      exact dvd_mul_right _ _

theorem v608917.w771254 (P : Nat.Primes) (x : v608917 P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨v608917.w983281 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem v608917.w953852 (P : Nat.Primes) (x : v608917 P) (h : ∀ k : ℕ, ((P : ℕ) : v608917 P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : v608917 P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : v608917 P) ∣ (b : v608917 P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end w439130.w906888
