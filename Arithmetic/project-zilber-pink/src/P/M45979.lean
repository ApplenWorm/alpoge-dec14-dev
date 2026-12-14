import Mathlib
import P.M39599
import P.M86903

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open w608183 (v921748)

theorem w730719 {l : ℕ} [Fact l.Prime] (v : v921748 l) (m : ℕ) (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  have e := v.nm (m : ℚ_[l])
  rw [map_natCast] at e
  rw [e]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem w664704 (w075365 : w608183.w210422) (p : ℕ) (w : ℂ)
    (hw : ∀ (l : ℕ) [Fact l.Prime] (v : v921748 l), l ≠ p → v.ν w ≤ 1) :
    ∀ m : ℕ, 0 < m → m.Coprime p → IsIntegral ℤ ((m : ℂ) * w) → IsIntegral ℤ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro m0 w871141 hm
  by_cases h1 : m = 1
  · subst h1; simpa using hm
  obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd h1
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' l hl.ne_one
  have lp : l ≠ p := by
    rintro rfl
    have : l ∣ Nat.gcd (l ^ e * k) l := Nat.dvd_gcd hlm dvd_rfl
    rw [w871141] at this
    exact hl.ne_one (Nat.dvd_one.1 this)
  have w450000 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at m0)
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hlm
    exact hk hlm
  have hex : ∃ a : ℕ, IsIntegral ℤ ((l : ℂ) ^ a * ((k : ℂ) * w)) :=
    ⟨e, by simpa [mul_assoc] using hm⟩
  classical
  have key : IsIntegral ℤ ((k : ℂ) * w) := by
    rcases h : Nat.find hex with _ | a
    · have := Nat.find_spec hex
      rw [h] at this
      simpa using this
    · have s := Nat.find_spec hex
      rw [h] at s
      have w131407 := Nat.find_min hex (show a < Nat.find hex by omega)
      obtain ⟨v, w573381⟩ := (w075365 l).2.2 _ a _ le_rfl s w131407
      have h2 : v.ν ((k : ℂ) * w) ≤ 1 := by
        rw [map_mul, w730719 v k hk, one_mul]
        exact hw l v lp
      have h3 : v.ν ((k : ℂ) * w) ^ (2 * (minpoly ℚ ((k : ℂ) * w)).natDegree) ≤ 1 :=
        pow_le_one₀ (v.ν.nonneg _) h2
      have h4 : (1 : ℝ) < (l : ℝ) ^ (a + 1) :=
        one_lt_pow₀ (by exact_mod_cast hl.one_lt) (Nat.succ_ne_zero a)
      linarith
  have w360882 : k < l ^ e * k := by
    have : 1 < l ^ e := Nat.one_lt_pow e0 hl.one_lt
    nlinarith
  exact ih k w360882 w450000 (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) w871141) key

theorem w895796 (w075365 : w608183.w210422) : w026662 := by
  intro p z hp hz w573381
  obtain ⟨y, w253539, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz).exists_integral_multiple
  have hN : IsIntegral ℤ (((y.natAbs : ℕ) : ℂ) * z) := by
    rcases Int.natAbs_eq y with h | h
    · rw [h] at hy; simpa [zsmul_eq_mul] using hy
    · have : IsIntegral ℤ (-(y • z)) := hy.neg
      rw [h] at this; simpa [zsmul_eq_mul] using this
  have w314287 : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 w253539
  obtain ⟨j, m, hmp, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd w314287 p hp.ne_one
  rw [hm] at hN
  refine ⟨j, w664704 w075365 p _ ?_ m ?_ ?_ ?_⟩
  · intro l _ v hl
    have lp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h)
    rw [map_mul, map_pow, w730719 v p lp, one_pow, one_mul]
    exact w573381 l v hl
  · exact Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hm; exact w314287 hm)
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  · convert hN using 1; push_cast; ring

theorem w633122 : w026662 := w895796 w608183.w119390.w075365

end w581521.w248003
