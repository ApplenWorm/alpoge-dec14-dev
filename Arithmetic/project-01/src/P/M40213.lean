import Mathlib
import P.M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V.w958478

open Polynomial w733392

noncomputable section

variable {w131897 : Type} [Field w131897]

local notation "φ" => algebraMap w131897[X] (RatFunc w131897)

theorem w093820 (p q : w131897[X]) (hq : q ≠ 0) :
    w053562 (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc w131897 := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective w131897)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective w131897)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective w131897
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold w053562
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem v308544 (l : w131897) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : w131897)

end

end w733392.V.w958478

namespace w733392.V

open Polynomial w733392 w733392.V.w958478

theorem w277325 : w603518 := by
  intro w131897 _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : w131897[X], d ≠ 0 ∧
      ξ = algebraMap w131897[X] (RatFunc w131897) n / algebraMap w131897[X] (RatFunc w131897) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective w131897
  have hd' : algebraMap w131897[X] (RatFunc w131897) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap w131897[X] (RatFunc w131897) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (v308544 l)
  have hq : algebraMap w131897[X] (RatFunc w131897) n / algebraMap w131897[X] (RatFunc w131897) d /
      algebraMap w131897[X] (RatFunc w131897) (f l) =
      algebraMap w131897[X] (RatFunc w131897) n / algebraMap w131897[X] (RatFunc w131897) (d * f l) := by
    rw [map_mul, div_div]
  unfold w007963 M
  rw [hq, w093820 _ _ hd, w093820 _ _ (mul_ne_zero hd (v308544 l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end w733392.V

namespace w733392.V.w958478

open Polynomial w733392

noncomputable section

variable {w131897 : Type} [Field w131897]

theorem w370432 (l : w131897) (w308160 : l ≠ 0) (w239942 : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr w308160.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr w239942.symm).isUnit

theorem w253228 [CharZero w131897] (l : w131897) (w308160 : l ≠ 0) (w239942 : l ≠ 1) (A B γ : w131897[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra w713276
  have w955620 : ¬ IsUnit B := fun h => w713276 (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, w713750⟩ := WfDvdMonoid.exists_irreducible_factor w955620 hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨w971503, w969555, w961026⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at w969555
    exact w961026 (w969555 ▸ w713750)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at w969555
  have w600512 : derivative B =
      C ((j : w131897) + 1) * q ^ j * derivative q * w971503 + q ^ (j + 1) * derivative w971503 := by
    rw [w969555, derivative_mul, derivative_pow_succ]
  have w226671 : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have n746359 : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h w713750)
  have w045500 : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have w912468 : ∀ c : w131897, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have w774279 := I
  rw [w600512, w969555] at w774279
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : w131897) + 1) * derivative q * w971503) =
        q ^ j * (q * (derivative (f l) * A * w971503 + 2 * f l * derivative A * w971503 -
          γ * q ^ (j + 1) * w971503 ^ 2 - 2 * f l * A * derivative w971503)) := by
      linear_combination (-1 : w131897[X]) * w774279
    have h := mul_left_cancel₀ w226671 key
    have hd : q ∣ 2 * f l * A * C ((j : w131897) + 1) * derivative q * w971503 := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (w912468 2 two_ne_zero (by rw [show (C 2 : w131897[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 n746359
        · exact absurd h3 (w912468 _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 w045500
    · exact absurd h1 w961026
  obtain ⟨f1, hf1⟩ := s1
  have w361111 : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (w370432 l w308160 w239942 q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at w774279
  have w362322 : q ^ (j + 1) * (A * w971503 * f1 * derivative q * (2 * C ((j : w131897) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * w971503 + 2 * f1 * derivative A * w971503 -
        2 * f1 * A * derivative w971503 - γ * q ^ j * w971503 ^ 2)) := by
    linear_combination (-1 : w131897[X]) * w774279
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) w362322
  have hd : q ∣ A * w971503 * f1 * derivative q * (2 * C ((j : w131897) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : w131897) + 1) - 1 : w131897[X]) = C (((2 * j + 1 : ℕ) : w131897)) := by
    have e1 : (((2 * j + 1 : ℕ) : w131897)) = 2 * ((j : w131897) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact n746359 h4
        · exact w961026 h4
      · exact w361111 h3
    · exact w045500 h2
  · exact w912468 _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem v738069 [CharZero w131897] (l : w131897) (A : w131897[X]) (α β : w131897)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have w617143 : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have w020316 : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have w209388 : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have w574720 : (X : w131897[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [w617143, w020316, w209388, w574720] at e
  have w713276 : ((2 * m + 3 : ℕ) : w131897) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply w713276
  have : A.coeff m * ((2 * m + 3 : ℕ) : w131897) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end w733392.V.w958478

namespace w733392.V

open Polynomial w733392 w733392.V.w958478

theorem w892847 : w663787 := by
  intro w131897 _ _ l w308160 w239942 z α β hz
  obtain ⟨A, B, w536209, hcop, rfl⟩ : ∃ A B : w131897[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap w131897[X] (RatFunc w131897) A / algebraMap w131897[X] (RatFunc w131897) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective w131897
  have hB0 := w536209.ne_zero
  have hB' : algebraMap w131897[X] (RatFunc w131897) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [w093820 _ _ hB0] at hz
    calc _ = algebraMap w131897[X] (RatFunc w131897) B ^ 2 *
          (algebraMap w131897[X] (RatFunc w131897) (derivative (f l)) *
            (algebraMap w131897[X] (RatFunc w131897) A / algebraMap w131897[X] (RatFunc w131897) B) +
          2 * algebraMap w131897[X] (RatFunc w131897) (f l) *
            (algebraMap w131897[X] (RatFunc w131897) (derivative A * B - A * derivative B) /
              algebraMap w131897[X] (RatFunc w131897) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := w253228 l w308160 w239942 A B _ w536209 hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := v738069 l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end w733392.V
