import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w985646 (ψ : Gal(M/K) →* ℂˣ) : w484103 K M ψ ⊤ = 1 := by
  unfold w484103
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem w782079 (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (w513829 : J ≠ ⊥) :
    w484103 K M ψ (I * J) = w484103 K M ψ I * w484103 K M ψ J := by
  unfold w484103
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using w513829),
    Multiset.map_add, Multiset.prod_add]

theorem w737408 (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : w484103 K M ψ p = ψ (v254319 K M p) := by
  unfold w484103
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem w939781 (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖w484103 K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have w462571 : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one w462571 Nat.card_pos.ne'
  unfold w484103
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end w507089

end v648205
