import P.M66891
import P.M50993

namespace w439130.w906888
open w357961 NumberField Module v896959

section
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem w923742 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (w527694 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.w546686 p (w404150 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := w058238 E S p hx hy0
  rw [← hy, w458846 E S p hm, padicValInt.eq_zero_of_not_dvd w527694] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem w774480 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.w546686 p (w404150 ω ι (x ^ k)) (E.st.e ι S) = k * A.w546686 p (w404150 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := w458846 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, w058238 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem w517052 : w786476 := by
  intro char w395860 A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S) = _
  have hw : A.v968609 (E.st.e ι S) := (w395860 A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have w579870 : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have w716609 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, w364097, hβ⟩ := w072798 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have w814361 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := w923742 E S ℓ w814361 hm w364097 hβ
  have w105254 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have w860583 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.w546686 p (w404150 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine w923742 E S p hα0 w105254 ?_ w860583
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have w449696 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := w860583
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have w791995 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 w449696
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 w791995
  have w029613 : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have w447181 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have w609077 : w370835 α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [w370835, v023688, w447181, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := w443765 E S char hw hα0
  rw [v746865.v918804, tsum_eq_single ℓ (fun p hp => by rw [v746865.w868590, tα p hp, ENNReal.toReal_zero, mul_zero]),
    v746865.w868590, w609077] at hτ
  have hα' : (A.w546686 ℓ (w404150 ω ι α) (E.st.e ι S)).toReal = j * w322504.w553964 S := by
    field_simp at hτ
    nlinarith [hτ]
  have w462571 := w774480 E S ℓ ha h
  rw [hab, w058238 E S ℓ hα0 w814361, tβ, add_zero] at w462571
  have w688553 : (h : ℝ) * (A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S)).toReal = j * w322504.w553964 S := by
    rw [← hα', w462571, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have w205049 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact w364097 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have w045145 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have w573381 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 w814361), w029613,
      padicValInt.eq_zero_of_not_dvd w205049, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * w322504.w553964 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast w573381
    apply mul_left_cancel₀ hh'.ne'
    rw [w688553, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (w497228 E S hw ℓ a)]

end w439130.w906888
