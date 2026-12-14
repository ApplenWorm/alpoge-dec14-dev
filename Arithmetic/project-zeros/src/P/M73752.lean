import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M71685
import P.M38374

namespace v648205.w538264.w107924

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma w370390 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, w544475, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, w544475, hQ.over.symm⟩

private lemma w630008 (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (w636409.w043416 w302545 χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (w636409.w043416 w302545 χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (w302545 K L χ).choose_spec.1 Q σ hσ
  change (w636409.w043416 w302545 χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem w381156 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (w092302 : ¬ w507089.w988379 K L p) :
    (w636409.w043416 w302545 χ).toFun p = (χ (w507089.v254319 K L p) : ℂ) := by
  obtain ⟨Q, w544475, hQ⟩ := w370390 (L := L) p hp
  have := w544475
  have w660186 := w507089.w715210 w092302 Q hQ
  have hfr := w507089.w015166 hab hp w092302 Q hQ
  have h := w630008 χ Q _ hfr (Or.inr w660186)
  rw [hQ] at h
  exact h

theorem w283224 (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (w636409.w043416 w302545 χ).modulus ≤ p) : w507089.w988379 K L p := by
  by_contra w092302
  have w713276 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := w381156 hab χ p hp w092302
  have h0 : (w636409.w043416 w302545 χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (w636409.w043416 w302545 χ).modulus := by
    by_contra h
    exact h0 (((w636409.w043416 w302545 χ).eq_zero_iff p w713276).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem w066837 {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (w636409.w043416 w302545 χ).modulus) :
    (w636409.w043416 w302545 χ).toFun I ^ n = 1 := by
  set c := w636409.w043416 (K := K) (L := L) w302545 χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, w544475, hQ⟩ := w370390 (L := L) p hp
    have := w544475
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := w630008 χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have w824370 : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have w527694 : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p w527694 hcp, ih ha w824370, one_mul]

end

end v648205.w538264.w107924
