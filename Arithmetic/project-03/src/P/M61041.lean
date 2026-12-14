module
public import P.M91289
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419
open NumberField IsDedekindDomain
open scoped Nat

theorem w151017 : w070107 := by
  intro L _ _ g l w hl w815067 α
  haveI := Fact.mk hl
  have hv1 : ∀ m : ℕ, w.valuation L (m : L) ≤ 1 := fun m => by simpa using w.valuation_le_one (m : 𝓞 L)
  set n := α.degree
  have hdvd : (∏ j, (α j)!) ∣ n ! := by
    rw [show n = ∑ j, α j from Finsupp.degree_eq_sum α]
    exact Nat.prod_factorial_dvd_factorial_sum _ _
  obtain ⟨c, hc⟩ := hdvd
  have h1 : w.valuation L (n ! : L) ≤ w.valuation L (∏ j, ((α j)! : L)) := by
    rw [hc, Nat.cast_mul, map_mul, Nat.cast_prod]
    exact mul_le_of_le_one_right' (hv1 c)
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero n) l hl.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.factorial_ne_zero n (by simpa using hnm)
  have he : e ≤ n := by
    have w573381 : padicValNat l (n !) = e := by
      rw [hnm, padicValNat.mul (pow_ne_zero _ hl.ne_zero) hm0, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hm, add_zero]
    have := sub_one_mul_padicValNat_factorial (p := l) n
    rw [w573381] at this
    have w239942 : 1 ≤ l - 1 := Nat.le_sub_of_add_le hl.two_le
    calc e ≤ (l - 1) * e := Nat.le_mul_of_pos_left e w239942
      _ = n - (l.digits n).sum := this
      _ ≤ n := Nat.sub_le _ _
  have hm1 : w.valuation L (m : L) = 1 := by
    refine le_antisymm (hv1 m) (not_lt.1 fun hlt => ?_)
    have hmem : (m : 𝓞 L) ∈ w.asIdeal := (w.valuation_lt_one_iff_mem (K := L) (m : 𝓞 L)).1 (by simpa using hlt)
    have hcop : IsCoprime (l : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hm)
    obtain ⟨a, b, hab⟩ := hcop
    have w261428 : (1 : 𝓞 L) ∈ w.asIdeal := by
      have := congrArg (Int.cast : ℤ → 𝓞 L) hab
      push_cast at this
      rw [← this]
      exact add_mem (Ideal.mul_mem_left _ _ w815067) (Ideal.mul_mem_left _ _ hmem)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 w261428)
  calc w.valuation L ((l : L) ^ (2 * n)) = w.valuation L (l : L) ^ n * w.valuation L (l : L) ^ n := by
        rw [map_pow, two_mul, pow_add]
    _ ≤ w.valuation L (l : L) ^ n * w.valuation L (l : L) ^ e :=
        mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' (hv1 l) he)
    _ = w.valuation L (l : L) ^ n * w.valuation L (n ! : L) := by
        rw [hnm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hm1, mul_one]
    _ ≤ _ := mul_le_mul' le_rfl h1

end w439130.w611278.w681870.w046419
