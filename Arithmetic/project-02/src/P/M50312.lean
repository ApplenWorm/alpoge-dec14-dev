import P.M59388

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w953738

theorem w643934 (A : v166225) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.v345744 ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem w729384 (eq : w963124) (fin : w072249) {A : v166225} {y z : A.M.F} {R : ℕ} (w971534 : A.w152852 y)
    (w001209 : A.w152852 z) (hy : w904492.w327685 y R) (hz : w904492.w327685 z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.v345744 ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i w971534 w001209 hy hz).2

theorem w174486 {A : v166225} {y : A.M.F} {R : ℝ} (hy : w510657 y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.v957260 (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.v957260 (y.step (i * 1)) :=
  w510657.w266065 one_pos hy A.v957260 A.w978364 A.w379882 (by rwa [mul_one])

theorem w745117 (merge : w232644.w665351) (sup : w461137.w230433) {A : v166225} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w904492.w327685 y R) (hz : w904492.w327685 z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.v345744 ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : w510657 y 1 R := w438137.2 hy
  have w646542 : w510657 z 1 R := w438137.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) w971534 w001209 my w646542 A.v957260 A.w978364 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have w761905 := w174486 my (r := R) le_rfl
  have w662402 := w174486 w646542 (r := R) le_rfl
  have w408164 := w174486 (my.box one_pos w646542) (r := 2 * R) (by push_cast; linarith)
  push_cast at w408164
  simp only [v166225.D, w761905, w662402, w408164]
  linarith

end w953738

open w953738 in
theorem w362019 (merge : w232644.w665351) (sup : w461137.w230433) (eq : w963124)
    (fin : w072249) : w953738 := by
  intro A y z R hR w971534 w001209 hy hz
  refine ⟨fun ℓ => w643934 A ℓ y z, fun s => ?_⟩
  have hs := (w729384 eq fin w971534 w001209 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (w643934 A ℓ y z)
  have ht := w745117 merge sup hR w971534 w001209 hy hz
  have w463900 : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.v345744 _ y z)]
  nlinarith

end w439130.w906888.v602443.Box
