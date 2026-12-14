module
public import P.M73343

@[expose] public section

namespace w439130.w409989

private theorem w841426 {p n k : ℕ} (hpn : p ∣ Nat.fib n)
    (hc : (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2])
    (w053627 : p ^ 2 ∣ Nat.fib (n * k)) :
    p ^ 2 ∣ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) := by
  have d1 : (p : ℤ) ^ 2 ∣ (Nat.fib n : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.2 hpn) 2
  have d2 : (p : ℤ) ^ 2 ∣ (Nat.fib (n * k) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 w053627
  have d3 := dvd_add (dvd_trans d1 hc.dvd) d2
  rw [sub_add_cancel] at d3
  exact_mod_cast d3

private theorem w011045 {p n j : ℕ} (hp : p.Prime) (hpn : p ∣ Nat.fib n) :
    ¬ p ∣ Nat.fib (n + 1) ^ j := by
  intro h
  have h1 := hp.dvd_of_dvd_pow h
  have hg : p ∣ Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) := Nat.dvd_gcd hpn h1
  rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem w965525 : w185888 := by
  intro h p n k hp hpn w013407 hpk w053627
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (dvd_zero p) hpk
    · exact hk
  have d := w841426 hpn (h n k hk) w053627
  obtain ⟨m, hm⟩ := hpn
  have w527694 : ¬ p ∣ m := by
    rintro ⟨l, rfl⟩
    exact w013407 ⟨l, by rw [hm]; ring⟩
  rw [hm, show k * (p * m) * Nat.fib (n + 1) ^ (k - 1) = p * (k * m * Nat.fib (n + 1) ^ (k - 1)) by
    ring, pow_two] at d
  have d' := (Nat.mul_dvd_mul_iff_left hp.pos).1 d
  rcases hp.dvd_mul.1 d' with h1 | h1
  · rcases hp.dvd_mul.1 h1 with h2 | h2
    · exact hpk h2
    · exact w527694 h2
  · exact w011045 hp ⟨m, hm⟩ h1

end w439130.w409989
