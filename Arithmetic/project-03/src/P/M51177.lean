module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

private theorem w537816 (q : ℤ) (F n t : ℕ) (hFn : F ≤ n) :
    ∀ m : ℕ, m ≠ 0 → m ≤ F → (m : ℤ) ∣ q ^ n * (q ^ (t * F.factorial) - 1) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact_mod_cast one_dvd _
  | prime_pow p k hp hk =>
    intro _ hpk
    have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpq : (p : ℤ) ∣ q
    · have w999132 : k ≤ n := ((Nat.lt_pow_self hp.one_lt).le.trans hpk).trans hFn
      apply Dvd.dvd.mul_right
      push_cast
      exact (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q w999132)
    · have hcop : IsCoprime q ((p ^ k : ℕ) : ℤ) := by
        push_cast
        exact ((w903077.coprime_iff_not_dvd.mpr hpq).pow_left).symm
      have w446516 : (p ^ k).totient ∣ t * F.factorial :=
        (Nat.dvd_factorial (Nat.totient_pos.mpr (pow_pos hp.pos k))
          ((Nat.totient_le _).trans hpk)).mul_left t
      obtain ⟨c, hc⟩ := w446516
      have hunit : IsUnit (q : ZMod (p ^ k)) := by
        obtain ⟨a, b, hab⟩ := hcop
        have h := congrArg (Int.cast : ℤ → ZMod (p ^ k)) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero, Int.cast_one] at h
        exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact h⟩
      have w462571 : (q : ZMod (p ^ k)) ^ (p ^ k).totient = 1 := by
        have h := ZMod.pow_totient hunit.unit
        rw [Units.ext_iff, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
        exact h
      have w245098 : ((p ^ k : ℕ) : ℤ) ∣ q ^ (t * F.factorial) - 1 := by
        rw [← CharP.intCast_eq_zero_iff (ZMod (p ^ k)) (p ^ k), hc, pow_mul]
        push_cast
        rw [w462571, one_pow, sub_self]
      exact Dvd.dvd.mul_left w245098 _
  | coprime a b ha hb hab iha ihb =>
    intro _ w099379
    have ha0 : a ≠ 0 := by omega
    have w055743 : b ≠ 0 := by omega
    have haF : a ≤ F := (Nat.le_mul_of_pos_right a (by omega)).trans w099379
    have hbF : b ≤ F := (Nat.le_mul_of_pos_left b (by omega)).trans w099379
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd (iha ha0 haF) (ihb w055743 hbF)

theorem w794305 : w159165 := by
  intro q M F hM w269173 n t hFn
  have w083233 : M.natAbs ≤ F := by
    rw [Int.abs_eq_natAbs] at w269173
    exact_mod_cast w269173
  have key := w537816 q F n t hFn M.natAbs (Int.natAbs_ne_zero.mpr hM)
    w083233
  rw [Int.natCast_dvd] at key
  have heq : q ^ (n + t * F.factorial) - q ^ n = q ^ n * (q ^ (t * F.factorial) - 1) := by
    ring
  rw [heq]
  exact Int.natAbs_dvd_natAbs.mp key

end w439130.v447140.v804606
