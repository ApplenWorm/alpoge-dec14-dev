module

public import P.M45441
public import P.M39212
import P.M88122

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961
open w903466 v767560

namespace w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w384365 (n : v.T.tow738040.X) : v.b 0 n = 0 := by
  simpa using v.w110835 0 0 0 n

theorem w995829 (y y' : w560912 𝔏) : dist (v.v885041 y) (v.v885041 y') ≤ dist y y' :=
  (v.w453492 y y').1.trans (w560912.w473092 v.w136977 y y')

theorem w344021 (y y' z z' : w560912 𝔏) :
    v.b y (v.v885041 z) - v.b y' (v.v885041 z') ≤ dist y y' * w225675 z + w225675 y' * dist z z' := by
  have w907786 : ∀ w, v.w907786 (v.v885041 w) = 0 := fun w => (v.w453492 w w).2.1
  have h₁ := (v.w453492 y y').2.2.2.2 (v.v885041 z) v887503.o (w907786 z) v.w464316
  have h₂ := (v.w453492 y' 0).2.2.2.2 (v.v885041 z) (v.v885041 z') (w907786 z) (w907786 z')
  rw [v.w206923, v.w206923, v.w128974] at h₁
  rw [v.w384365, v.w384365] at h₂
  have e₁ : dist y.w219048 y'.w219048 * w225675 z.w219048 ≤ dist y y' * w225675 z :=
    mul_le_mul (w560912.w473092 v.w136977 y y') (w560912.w257955 v.w136977 z) (w603083 _) dist_nonneg
  have e₂ : dist y'.w219048 (0 : w560912 𝔏).w219048 * dist (v.v885041 z) (v.v885041 z') ≤ w225675 y' * dist z z' :=
    mul_le_mul (w560912.w473092 v.w136977 y' 0) (v.w995829 z z') dist_nonneg (w603083 _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end w877358

namespace v746865
variable {A : v746865}

theorem w755473 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.w087282 ℓ u y z = 0 := by
  rw [w087282, h, Nat.cast_zero, ((A.pl ℓ).w453492 z z).2.2.2.1, w877358.w206923, mul_zero]

theorem w203775 (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.w087282 ℓ u y z) (A.w464261 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.w087282 ℓ 0 y z = 0 := fun ℓ => w755473 (padicValInt.zero) y z
    simpa only [w464261, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [w119051 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    w755473 (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem w152468 (u : ℤ) (y y' z z' : A.M.F) :
    A.w464261 u y z - A.w464261 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * w225675 z + w225675 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((w203775 u y z).sub (w203775 u y' z'))
    ((w000981 u).mul_right _)
  have h := (A.pl ℓ).w344021 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [w889675, w903466.v039638, NNReal.coe_natCast] at h
  rw [w087282, w087282, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem w062997 (u : ℤ) (z : A.M.F) : A.w464261 u 0 z = 0 := by
  simp only [w464261, w087282, w877358.w384365, mul_zero, finsum_zero]

theorem w421578 (u : ℤ) (y z : A.M.F) : |A.w464261 u y z| ≤ Real.log |(u : ℝ)| * (w225675 y * w225675 z) := by
  have h₁ := w152468 u y 0 z z
  have h₂ := w152468 u 0 y z z
  rw [w062997, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [w225675]; linarith, by rw [w225675]; linarith⟩

theorem w255571 {v' u : ℤ} (w573381 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.w464261 (v' * u ^ r) y z - A.w464261 u y w| ≤
      Real.log |(v' : ℝ)| * (w225675 y * w225675 z) + Real.log |(u : ℝ)| * (w225675 y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.w087282 ℓ (v' * u ^ r) y z - A.w087282 ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (w225675 y * w225675 z) +
        Real.log ℓ * padicValInt ℓ u * (w225675 y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul w573381 (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [w087282, w087282, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have w305471 : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * w225675 z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [w903466.v039638, ← mul_smul, w373261, dist_comm _ w, w225675]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).w344021 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).w344021 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left w305471 (w603083 y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (w203775 (v' * u ^ r) y z).sub (w203775 u y w)
  have bound := ((w000981 v').mul_right (w225675 y * w225675 z)).add
    ((w000981 u).mul_right (w225675 y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end v746865

end w357961
