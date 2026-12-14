import P.M49747

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w738162.w209100.v389074
open w541206

section Ring

variable {R : Type} [CommRing R]

private theorem v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem w554932 (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [v544131, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp
  · rw [if_neg h, if_neg (by omega), mul_zero]

private theorem w244470 (k : ℤ) (c : R) (g : R⸨X⸩) :
    LaurentSeries.derivative R (single k c * g) =
      single (k - 1) ((k : R) * c) * g + single k c * LaurentSeries.derivative R g := by
  ext n
  rw [HahnSeries.coeff_add, v544131, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, v544131, show n - (k - 1) = n + 1 - k by ring,
    show n - k + 1 = n + 1 - k by ring]
  push_cast
  ring

private theorem v265473 (F : PowerSeries R) :
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R F) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative (R := R) F) := by
  ext n
  rw [v544131, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), mul_zero]
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, Int.natAbs_natCast]
    push_cast
    ring

private theorem w094648 (f : R⸨X⸩) :
    f = single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem v269615 (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) = LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  obtain ⟨a, F, rfl⟩ : ∃ (a : ℤ) (F : PowerSeries R), f = single a 1 * HahnSeries.ofPowerSeries ℤ R F := ⟨_, _, w094648 f⟩
  obtain ⟨b, G, rfl⟩ : ∃ (b : ℤ) (G : PowerSeries R), g = single b 1 * HahnSeries.ofPowerSeries ℤ R G := ⟨_, _, w094648 g⟩
  have hab : (single a (1 : R) : R⸨X⸩) * single b 1 = single (a + b) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have hsum : (single (a + b - 1) (((a + b : ℤ) : R) * 1) : R⸨X⸩) =
      single (a - 1) ((a : R) * 1) * single b 1 + single a 1 * single (b - 1) ((b : R) * 1) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, show a - 1 + b = a + b - 1 by ring,
      show a + (b - 1) = a + b - 1 by ring, ← HahnSeries.single_add]
    congr 1
    push_cast
    ring
  have w728137 : single a (1 : R) * HahnSeries.ofPowerSeries ℤ R F * (single b 1 * HahnSeries.ofPowerSeries ℤ R G) =
      single (a + b) 1 * HahnSeries.ofPowerSeries ℤ R (F * G) := by
    rw [← hab, map_mul]
    ring
  rw [w728137, w244470, w244470, w244470, v265473, v265473,
    v265473, Derivation.leibniz, hsum, ← hab, smul_eq_mul, smul_eq_mul, map_add,
    map_mul (HahnSeries.ofPowerSeries ℤ R), map_mul (HahnSeries.ofPowerSeries ℤ R),
    map_mul (HahnSeries.ofPowerSeries ℤ R)]
  ring

end Ring

section Field

variable {E : Type} [Field E]

private theorem w934934 {a b : ℤ} {x y : E⸨X⸩} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : ∀ m < a + b, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  obtain ⟨hi, hj, hs⟩ := hij
  have ha : a ≤ w842588.1 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hi (hx _ (by omega))
  have hb : b ≤ w842588.2 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hj (hy _ (by omega))
  omega

private theorem w916418 {y : E⸨X⸩} (hy : ∀ m < 0, y.coeff m = 0) :
    ∀ m < 0, (LaurentSeries.derivative E y).coeff m = 0 := by
  intro m hm
  rw [v544131]
  rcases (show m + 1 < 0 ∨ m + 1 = 0 by omega) with h | h
  · rw [hy _ h, mul_zero]
  · rw [h]
    simp

private def w316019 (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ :=
  LaurentSeries.derivative E (Φ y) - Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1))

variable {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}

private theorem w551969 (x y : E⸨X⸩) : w316019 Φ (x + y) = w316019 Φ x + w316019 Φ y := by
  simp only [w316019, map_add]
  ring

private theorem w759458 {ι : Type} (s : Finset ι) (t : ι → E⸨X⸩) :
    w316019 Φ (∑ i ∈ s, t i) = ∑ i ∈ s, w316019 Φ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w316019]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, w551969, ih]

private theorem w594848 (x y : E⸨X⸩) : w316019 Φ (x * y) = Φ x * w316019 Φ y + Φ y * w316019 Φ x := by
  simp only [w316019, map_mul, v269615, map_add]
  ring

private theorem w022493 (c : E) : w316019 Φ (single 0 c) = 0 := by
  rw [w316019, w554932, ← w752861, AlgEquiv.commutes, w752861,
    w554932]
  simp

private theorem w209579 : w316019 Φ (single 1 1) = 0 := by
  rw [w316019, w554932]
  simp

private theorem w406348 (k : ℕ) : w316019 Φ (single (k : ℤ) 1) = 0 := by
  induction k with
  | zero => exact w022493 1
  | succ k ih =>
    rw [show (single ((k + 1 : ℕ) : ℤ) (1 : E) : E⸨X⸩) = single (k : ℤ) 1 * single 1 1 by
      rw [HahnSeries.single_mul_single, mul_one]; push_cast; rfl, w594848, ih, w209579]
    simp

private theorem w476053 (k : ℤ) (c : E) : w316019 Φ (single k c) = 0 := by
  have hk : w316019 Φ (single k 1) = 0 := by
    rcases le_or_gt 0 k with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact w406348 n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have h1 : (single k (1 : E) : E⸨X⸩) * single (n : ℤ) 1 = single 0 1 := by
        rw [HahnSeries.single_mul_single, mul_one, show k + n = 0 by omega]
      have h2 := congrArg (w316019 Φ) h1
      rw [w594848, w406348, w022493, mul_zero, zero_add] at h2
      have w713276 : Φ (single (n : ℤ) 1) ≠ 0 := by
        rw [Ne, map_eq_zero_iff Φ Φ.injective]
        exact HahnSeries.single_ne_zero one_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left w713276
  rw [show (single k c : E⸨X⸩) = single 0 c * single k 1 by rw [HahnSeries.single_mul_single, zero_add, mul_one],
    w594848, hk, w022493]
  simp

private theorem w117158 (H : PowerSeries E) (N : ℕ) :
    H = ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i H) * PowerSeries.X ^ i +
      PowerSeries.X ^ N * PowerSeries.mk fun i => PowerSeries.coeff (i + N) H := by
  ext m
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, PowerSeries.coeff_mk]
  by_cases hm : m < N
  · rw [if_pos hm, if_neg (by omega), add_zero]
  · rw [if_neg hm, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

variable {μ : Eˣ}

private theorem w196525 (hΦ : w575226 μ Φ) {n : ℤ} {y : E⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    ∀ m < n, (Φ y).coeff m = 0 :=
  (hΦ n y hy).1

private theorem w848590 (hΦ : w575226 μ Φ) (H : PowerSeries E) : w316019 Φ (H : E⸨X⸩) = 0 := by
  ext n
  rw [HahnSeries.coeff_zero]
  set N := n.toNat + 1
  set T := PowerSeries.mk fun i => PowerSeries.coeff (i + N) H
  have hsplit := congrArg (fun P : PowerSeries E => (P : E⸨X⸩)) (w117158 H N)
  simp only [map_add, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hsplit
  have hneg : ∀ m < 0, (T : E⸨X⸩).coeff m = 0 := fun m hm => by
    rw [PowerSeries.coeff_coe, if_pos hm]
  have hT : ∀ m < 0, (w316019 Φ (T : E⸨X⸩)).coeff m = 0 := by
    intro m hm
    have w513829 : ∀ m < 0, (LaurentSeries.derivative E (Φ (single 1 1))).coeff m = 0 := by
      refine w916418 fun m hm => w196525 hΦ (n := 1) (fun m hm => ?_) m (by omega)
      rw [HahnSeries.coeff_single, if_neg (by omega)]
    have h1 := w916418 (w196525 hΦ hneg) m hm
    have h2 := w934934 (w196525 hΦ (w916418 hneg)) w513829 m (by omega)
    rw [w316019, HahnSeries.coeff_sub, h1, h2, sub_zero]
  have hN : ∀ m < (N : ℤ), (Φ (single (N : ℤ) 1)).coeff m = 0 :=
    w196525 hΦ fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]
  have w462571 : ∀ k : ℕ, (single (1 : ℤ) (1 : E) : E⸨X⸩) ^ k = single (k : ℤ) 1 := fun k => by
    rw [HahnSeries.single_pow]
    simp
  simp only [w462571] at hsplit
  rw [hsplit, w551969, w759458, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [w594848, w476053, mul_zero, add_zero]
    exact w934934 hN hT n (by omega)
  · rw [HahnSeries.C_apply, HahnSeries.single_mul_single, w476053]

theorem w218434 {E : Type} [Field E] {μ : Eˣ} {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}
    (hΦ : w575226 μ Φ) (y : E⸨X⸩) : LaurentSeries.derivative E (Φ y) =
      Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1)) := by
  have h : w316019 Φ y = 0 := by
    rw [w094648 y, w594848, w848590 hΦ, w476053]
    simp
  exact sub_eq_zero.mp h

end Field

end w439130.w705092.w738162.w209100.v389074
