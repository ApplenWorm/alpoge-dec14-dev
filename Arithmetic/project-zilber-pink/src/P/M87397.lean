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
  have h := v.w110835 0 0 0 n
  rwa [w560912.w352774, w903466.v720974, NNReal.coe_zero, zero_mul] at h

theorem w995829 (y y' : w560912 𝔏) : dist (v.v885041 y) (v.v885041 y') ≤ dist y y' :=
  (v.w453492 y y').1.trans (w560912.w473092 v.w136977 y y')

private theorem w712728 (y z z' : w560912 𝔏) :
    |v.b y (v.v885041 z) - v.b y (v.v885041 z')| ≤ w225675 y * dist z z' := by
  have h := (v.w453492 y 0).2.2.2.2 (v.v885041 z) (v.v885041 z') (v.w453492 z z).2.1
    (v.w453492 z' z').2.1
  rw [v.w384365, v.w384365, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (w560912.w473092 v.w136977 y 0) (v.w995829 z z') dist_nonneg
    dist_nonneg)

theorem w344021 (y y' z z' : w560912 𝔏) :
    v.b y (v.v885041 z) - v.b y' (v.v885041 z') ≤ dist y y' * w225675 z + w225675 y' * dist z z' := by
  have h₁ := (v.w453492 y y').2.2.2.2 (v.v885041 z) v887503.o (v.w453492 z z).2.1 v.w464316
  rw [v.w206923, v.w206923, sub_zero, sub_zero, v.w128974] at h₁
  have h₂ := (le_abs_self _).trans (v.w712728 y' z z')
  have h₃ : dist y.w219048 y'.w219048 * w225675 z.w219048 ≤ dist y y' * w225675 z :=
    mul_le_mul (w560912.w473092 v.w136977 y y') (w560912.w257955 v.w136977 z) (w903466.w603083 _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end w877358

namespace v746865
variable {A : v746865}

theorem w755473 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.w087282 ℓ u y z = 0 := by
  rw [w087282, h, Nat.cast_zero, ((A.pl ℓ).w453492 z z).2.2.2.1, (A.pl ℓ).w206923, mul_zero]

private theorem w105251 (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.w087282 ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have w573381 : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (w755473 h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => w573381 (by rw [h, padicValNat_zero_right])⟩

theorem w203775 (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.w087282 ℓ u y z) (A.w464261 u y z) := by
  rw [w464261, finsum_eq_sum _ (w105251 u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem w743434 {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem w152468 (u : ℤ) (y y' z z' : A.M.F) :
    A.w464261 u y z - A.w464261 u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * w225675 z + w225675 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((w203775 u y z).sub (w203775 u y' z'))
    ((w000981 u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).w344021 y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [w903466.w889675, w903466.v039638] at h
  simp only [w087282, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem w062997 (u : ℤ) (z : A.M.F) : A.w464261 u 0 z = 0 := by
  simp only [w464261, w087282, w877358.w384365, mul_zero, finsum_zero]

theorem w421578 (u : ℤ) (y z : A.M.F) :
    |A.w464261 u y z| ≤ Real.log |(u : ℝ)| * (w225675 y * w225675 z) := by
  have h₁ := w152468 u y 0 z z
  have h₂ := w152468 u 0 y z z
  rw [w062997, sub_zero] at h₁
  rw [w062997, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, w903466.w986523] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (w225675 y * w225675 z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem w255571 {v' u : ℤ} (w573381 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.w464261 (v' * u ^ r) y z - A.w464261 u y w| ≤
      Real.log |(v' : ℝ)| * (w225675 y * w225675 z) +
        Real.log |(u : ℝ)| * (w225675 y * dist w ((r : ℝ≥0) • z)) := by
  refine w743434 ((w203775 _ y z).sub (w203775 u y w))
    (((w000981 v').mul_right _).add ((w000981 u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul w573381 (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * w225675 z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [w903466.w373261, e, w903466.v039638, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [w087282, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (w225675 y * (a * w225675 z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).w712728 y _ _).trans
          (mul_le_mul_of_nonneg_left hd (w903466.w603083 _))) hl
    _ = _ := by ring

end v746865

end w357961
