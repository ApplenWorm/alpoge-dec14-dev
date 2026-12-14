import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M45720

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem w354747 (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem w925346 (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have w713276 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime w713276).mp hpr).isMaximal w713276

theorem w912772 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (w507089.w836705.v490912 K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ w507089.w836705.w066961 K S) (w463475 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have w791419 : (b : K) ≠ 0 := by exact_mod_cast w055743
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have w754444 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w142204 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w382367 : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) w791419)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have w348480 : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) w791419) := by
    rw [w382367, map_mul, map_inv, mul_inv_eq_one] at w463475
    exact w463475
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases w022361 : P.IsMaximal
    · by_cases w572634 : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, w572634⟩
        have h2 := hV b (Units.mk0 (b : K) w791419) rfl ⟨P, w572634⟩
        rw [w348480, h2] at h1
        have h3 : w507089.w836705.v490912 K (Ideal.span {b}) P = w507089.w836705.v490912 K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold w507089.w836705.v490912 at h3
        convert h3.symm
      · have : P.IsPrime := w022361.isPrime
        have w883883 : y ∈ w507089.w836705.w186004 K P 0 := by
          simp only [w507089.w836705.w066961, Subgroup.mem_iInf] at hy
          exact hy P ⟨w022361, w572634⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (w507089.w836705.w306059 P 0 y).mp w883883
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have w020118 : algebraMap (𝓞 K) K b ≠ 0 := w791419
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have w333658 : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have w703682 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have w930499 : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul w754444 w703682,
          UniqueFactorizationMonoid.normalizedFactors_mul w142204 w930499, Multiset.count_add,
          w354747 z P hz, w354747 x P hx,
          add_zero] at hc
        exact hc
    · rw [w925346 _ P w022361, w925346 _ P w022361]
  have w979145 : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors w754444 w142204).mpr hfac
  have w477261 : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp w979145).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp w477261
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end v648205.w538264.w107924
