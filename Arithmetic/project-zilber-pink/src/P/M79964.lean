import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w833856 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (C : Ideal (𝓞 M)) (hC : C ≠ ⊥) :
    ((v.asIdeal.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣
      FractionalIdeal.count K v ((Ideal.relNorm (𝓞 K) C : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  classical
  induction C using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hC
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top, FractionalIdeal.coeIdeal_top,
      FractionalIdeal.count_one]
    exact dvd_zero _
  | h₃ a P ha hP ih =>
    have hP0 : P ≠ ⊥ := hP.ne_zero
    rw [map_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.count_mul K v
      (FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hP0))
      (FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr ha))]
    refine dvd_add ?_ (ih ha)
    have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hP0).mp hP
    have w022361 : P.IsMaximal := hPp.isMaximal hP0
    have hp0 : P.under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot (𝓞 K) hP0
    obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        w.asIdeal = P.under (𝓞 K) := ⟨⟨P.under (𝓞 K), inferInstance, hp0⟩, rfl⟩
    have hrel : Ideal.relNorm (𝓞 K) P = w.asIdeal ^ P.inertiaDeg (𝓞 K) := by
      rw [hw]
      exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))
    rw [hrel, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]
    by_cases hwv : w = v
    · subst hwv
      rw [FractionalIdeal.count_self, mul_one]
      have : P.LiesOver w.asIdeal := by rw [hw]; infer_instance
      rw [Ideal.inertiaDegIn_eq_inertiaDeg w.asIdeal P Gal(M/K)]
    · rw [FractionalIdeal.count_maximal_coprime K v hwv, mul_zero]
      exact dvd_zero _

end w836705

end w507089

end v648205
