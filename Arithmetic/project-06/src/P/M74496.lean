module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace w387988

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def w684610 (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem w794088 (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * w684610 u := by
  have h := u.mul_inv
  rw [w684610]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem w080617 (u v : (PowerSeries A)ˣ) : w684610 (u * v) = w684610 u + w684610 v := by
  have hu := u.mul_inv
  have w573381 := v.mul_inv
  simp only [w684610, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, w573381, mul_one, mul_one, add_comm]

private theorem w313406 : w684610 (1 : (PowerSeries A)ˣ) = 0 := by
  simp [w684610]

private noncomputable def w632589 : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (w684610 u)
  map_one' := by rw [w313406, ofAdd_zero]
  map_mul' u v := by rw [w080617, ofAdd_add]

theorem w792618 (u : (PowerSeries A)ˣ) (e : ℤ) :
    w684610 (u ^ e) = C (e : A) * w684610 u := by
  have h := map_zpow (w632589 (A := A)) u e
  change Multiplicative.ofAdd (w684610 (u ^ e)) = Multiplicative.ofAdd (w684610 u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem w717034 {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    w684610 (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * w684610 (u i) := by
  have h := map_prod (w632589 (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (w684610 (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (w684610 (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => w792618 (u i) (e i)

end w387988
