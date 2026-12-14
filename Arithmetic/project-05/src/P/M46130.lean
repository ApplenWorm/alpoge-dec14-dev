module
public import P.M73343
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace w439130.w409989

namespace w720967

private lemma w909802 {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end w720967

open w720967 in
theorem w149563 : w720967 := by
  intro w963259 w313177 p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, w203289⟩ := w963259 p hp h2
  have w376289 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast w909802 hp Nat.prime_two h2
  have w264277 : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast w909802 hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have w423081 : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p w264277 with hu | hu
  · have w245098 : p % 5 = 1 ∨ p % 5 = 4 := (w313177 p hp h2 h5).mp hu
    have hidx : w467014 p = p - 1 := by simp [w467014, w245098]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF w203289
    have w287449 : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [w203289]; ring
      exact mul_left_cancel₀ w376289 h
    rw [w423081, Nat.cast_add, hF] at w287449
    simpa using w287449
  · have w713276 : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply w376289
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have w245098 : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => w713276 ((w313177 p hp h2 h5).mpr h)
    have hidx : w467014 p = p + 1 := by simp [w467014, w245098]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at w203289
    exact (mul_eq_zero.mp w203289).resolve_left w376289

end w439130.w409989
