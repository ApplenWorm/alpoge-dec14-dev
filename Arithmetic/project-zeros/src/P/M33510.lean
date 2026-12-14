import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M61082
import P.M08558
import P.M91238
import P.M78090
import P.M92301

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

private lemma w155245 (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma w904875 (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ w836705.v490912 K m p := by
  have hp0 : p ≠ ⊥ := w155245 K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have w725415 := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at w725415
  exact w725415

theorem w276177 : w603684 := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := w836705.w613759 (K := K) (M := M)
  have w336326 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / w836705.w308719 K M p ≤ w836705.w111975 K M p k :=
    fun p hp => (w836705.w492374 hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using w336326
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have w509523 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w155245 K p ((hR p).1 hp).1)
  have w435260 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ w988379 K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have w765190 : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := w765190.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro w092302
      have w718960 : p ∈ R := (hR p).2 ⟨hp, w092302⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ w718960)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, w509523, w435260, fun m hm hle => ?_⟩
  obtain ⟨T, hT, w454556, w115324⟩ := w836705.w321975 (M := M) m hm
  set S := T ∪ w836705.v928440 K m with w677583
  have w092302 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K M p → m ≤ p :=
    fun p hp hr => hle.trans ((w435260 p hp).2 hr)
  have G := w836705.w237961 m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) w092302 w454556
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have w825365 : w836705.w853607 K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, w513829, heq, hsupp⟩ := w115324 I hI
    exact ⟨J, a, b, ha, hb, w513829, heq, fun Q hQ w417636 => Finset.mem_union_left _ (hsupp Q hQ w417636)⟩
  have w165393 : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ w836705.v490912 K m p := w904875 K m p hm hp 1 (by rw [pow_one]; exact w092302 p hp hr)
    unfold w836705.v928440
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := w836705.w355823 hcyc S hS w825365 w165393 (w836705.v490912 K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, w836705.w111975 K M p (w836705.v490912 K m p) with hΛ
  set X := ∏ p ∈ S, n / w836705.w308719 K M p with hX
  set I := (w836705.w375808 K M S (w836705.v490912 K m)).relIndex (w836705.w066961 K S) with hI
  set h := w618426 K M m with hh
  set r := (w685162 K M).card with hr
  have w600442 : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : w988379 K M p
    · have w718960 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p w718960
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ w836705.v490912 K m p := by
        apply w904875 K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ w718960))
      exact h1.trans h2
    · exact (w836705.w492374 hcyc p (hS p hp)).2 hpr _
  have w437185 : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := w836705.w197643 (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have w492960 : 0 < 2 ^ r := pow_pos (by norm_num) _
  have w255548 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le w437185 w600442) w492960
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ w600442
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key w255548

end w507089

end v648205
