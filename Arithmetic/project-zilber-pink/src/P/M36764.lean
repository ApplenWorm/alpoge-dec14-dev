import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M27301
import P.M93924

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def w575179 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem w388803 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : v928440 K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : w575179 S I ≠ ⊥ ∧ IsCoprime (w575179 S I) m := by
  constructor
  · intro h
    have hd : w575179 S I ∣ I := by
      have h1 : w575179 S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, w569101⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have w190203 : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have w681560 : q.IsPrime := (Ideal.prime_iff_isPrime w190203).mp hqp
    have w780477 : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w190203 w681560
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', w102487, w724704⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at w724704
      apply w569101
      apply hS
      unfold v928440
      rw [Multiset.mem_toFinset, w724704]
      exact w102487
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra w713276
    exact hnot ((w780477.eq_of_le w713276 le_sup_left).symm ▸ le_sup_right)

private theorem w736514 (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (w513829 : J ≠ ⊥) : w575179 S (I * J) = w575179 S I * w575179 S J := by
  unfold w575179
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem w093635 (S : Finset (Ideal (𝓞 K))) : w575179 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold w575179
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem w783275 (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (w513829 : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : v043024.w840589 (M := M) hI = v043024.w840589 w513829 := by
  subst h
  rfl

private theorem w121346 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : v043024.w471688 K M m) :
    IsUnit x := by
  have : IsCancelMul (v043024.w471688 K M m) := v043024.w590937 K M m
  have : Finite (v043024.w471688 K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [v043024.w619487]
    exact (w036755 (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : v043024.w471688 K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem w411662 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : v928440 K m ⊆ S) :
    ∃ Φ : Kˣ →* (v043024.w471688 K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : v043024.w471688 K M m) =
        v043024.w840589 (w388803 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : v043024.w471688 K M m →* (v043024.w471688 K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => w121346 m hm x)
  let c : 𝓞 K → (v043024.w471688 K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (v043024.w840589 (w388803 m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← v043024.w533712 (K := K) (M := M) (m := m)]
    apply w783275
    rw [Ideal.span_singleton_one, w093635]
  have w735892 : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← v043024.w368251]
    apply w783275
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact w736514 S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← w735892 x y' hx hy', ← w735892 x' y hx' hy, h]
  have w281511 : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have w721472 : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply w281511
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ w281511).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ w281511).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (v043024.w471688 K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [w721472 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [w721472 (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          w735892 _ _ (hnum a) (hnum b), w735892 _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (v043024.w471688 K M m)ˣ) : v043024.w471688 K M m) = _
  rw [w721472 a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end w836705

end w507089

end v648205
