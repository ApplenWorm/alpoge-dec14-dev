import P.M24923

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889.w735001

private theorem w582974 (f : ℂ⸨X⸩) (n : ℤ) : (w107538 f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  simp [w107538, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

private theorem w333976 (F : PowerSeries ℂ) :
    w107538 (HahnSeries.ofPowerSeries ℤ ℂ F) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) F) := by
  ext n
  rw [w582974, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · simp only [h, ↓reduceIte]
    by_cases h1 : n + 1 < 0
    · simp only [h1, ↓reduceIte, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, mul_comm]
    push_cast; ring

private theorem w720794 (m : ℤ) (h : ℂ⸨X⸩) :
    w107538 (HahnSeries.single m 1 * h) =
      algebraMap ℂ ℂ⸨X⸩ (m : ℂ) * (HahnSeries.single (m - 1) 1 * h) +
        HahnSeries.single m 1 * w107538 h := by
  ext n
  simp only [HahnSeries.coeff_add, w582974, HahnSeries.coeff_single_mul,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    one_mul]
  rw [show n + 1 - m = n - (m - 1) by ring, show n - m + 1 = n - (m - 1) by ring]
  push_cast; ring

private theorem w498666 (m n : ℤ) :
    (HahnSeries.single (m + n) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single m 1 * HahnSeries.single n 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

theorem w351506 (f g : ℂ⸨X⸩) : w107538 (f * g) = w107538 f * g + f * w107538 g := by
  obtain ⟨a, P, rfl⟩ : ∃ a P, f = HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ b Q, g = HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart g).symm⟩
  have hPQ : w107538 (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      w107538 (HahnSeries.ofPowerSeries ℤ ℂ P) * HahnSeries.ofPowerSeries ℤ ℂ Q +
        HahnSeries.ofPowerSeries ℤ ℂ P * w107538 (HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [← map_mul, w333976, w333976, w333976, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have e : HahnSeries.single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      HahnSeries.single (a + b) 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [w498666]; ring
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  rw [e, w720794, w720794, w720794, hPQ]
  have h1 : (HahnSeries.single (a + 1 + (b + 1)) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 *
        HahnSeries.single 1 1 := by
    simp only [← w498666]; ring_nf
  have h2 : (HahnSeries.single (a + 1 + (b + 1) - 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 := by
    simp only [← w498666]; ring_nf
  have h3 : (HahnSeries.single (a + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single 1 1 :=
    w498666 a 1
  have h4 : (HahnSeries.single (b + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single b 1 * HahnSeries.single 1 1 :=
    w498666 b 1
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right, h3, h4]
  simp only [Int.cast_add, Int.cast_one, map_add, map_one]
  ring_nf

private theorem w559741 (c : ℂ) : w107538 (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  ext n
  rw [w582974, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

def w459871 : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := w107538
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, w351506, w559741, zero_mul, zero_add,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  map_one_eq_zero' := by
    ext n
    change (w107538 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [← map_one (algebraMap ℂ ℂ⸨X⸩), w559741]
  leibniz' f g := by
    change w107538 (f * g) = f • w107538 g + g • w107538 f
    rw [w351506, smul_eq_mul, smul_eq_mul]; ring

theorem w204094 (f : ℂ⸨X⸩) : w459871 f = w107538 f := rfl

theorem w544988 (P : ℂ[X]) (y : ℂ⸨X⸩) : w107538 (aeval y P) = aeval y (derivative P) * w107538 y := by
  rw [← w204094, Derivation.map_aeval, smul_eq_mul, w204094]

theorem w574103 {f : ℂ⸨X⸩} (hf : f ≠ 0) (ho : f.order ≠ 0) : w107538 f ≠ 0 := by
  intro h
  have := congrArg (fun g : ℂ⸨X⸩ => g.coeff (f.order - 1)) h
  simp only [w582974, sub_add_cancel, HahnSeries.coeff_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ho (by exact_mod_cast h1)
  · exact hf (HahnSeries.coeff_order_eq_zero.mp h1)

theorem w765690 {φ : ℂ⸨X⸩} (hφ : φ.order < 0) {p : ℂ[X]} (hp : p ≠ 0) : aeval φ p ≠ 0 := by
  induction h : p.natDegree generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C]
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero h, C_eq_zero]
    exact (algebraMap ℂ ℂ⸨X⸩).injective (h0.trans (map_zero _).symm)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hr
    have w190203 : p /ₘ (X - C r) ≠ 0 := by
      intro w190203; rw [w190203, mul_zero] at hq; exact hp hq.symm
    have w795580 : (p /ₘ (X - C r)).natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero r) w190203
      rw [hq, h, natDegree_X_sub_C] at this; omega
    rw [← hq, map_mul]
    refine mul_ne_zero ?_ (ih w190203 w795580)
    rw [map_sub, aeval_X, aeval_C, sub_ne_zero]
    intro he
    rw [he, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

end w439130.w705092.w303889.w735001
