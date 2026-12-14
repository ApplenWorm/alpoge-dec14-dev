import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import P.M39212

section

namespace w403962

theorem w862778 {r : ℚ} (hr : r ≠ 0) :
    {q : Nat.Primes | padicValRat q r ≠ 0}.Finite := by
  have w713276 : r.num.natAbs * r.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) r.den_nz
  refine (((r.num.natAbs * r.den).divisors.finite_toSet).preimage
    Subtype.val_injective.injOn).subset fun q hq => ?_
  by_contra h
  simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors, not_and_or, w713276,
    not_not, or_false] at h
  have h1 : ¬((q : ℕ) : ℤ) ∣ r.num := fun hd => h (dvd_mul_of_dvd_left (Int.natCast_dvd.1 hd) _)
  have h2 : ¬(q : ℕ) ∣ r.den := fun hd => h (dvd_mul_of_dvd_right hd _)
  exact hq (by rw [padicValRat, padicValInt.eq_zero_of_not_dvd h1,
    padicValNat.eq_zero_of_not_dvd h2]; simp)

theorem w300523 {r : ℚ} (hr : r ≠ 0) :
    HasSum (fun q : Nat.Primes => (padicValRat q r : ℝ) * Real.log (q : ℕ))
      (Real.log |(r : ℝ)|) := by
  have hnum : (r.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have w463900 : Real.log |(r : ℝ)| = Real.log |(r.num : ℝ)| - Real.log |((r.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (abs_ne_zero.2 hnum) (abs_ne_zero.2 hden)]
    push_cast
    rfl
  rw [w463900]
  refine ((w357961.w000981 r.num).sub
    (w357961.w000981 (r.den : ℤ))).congr_fun fun q => ?_
  rw [padicValRat, padicValInt.of_nat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

theorem w744242 {φ : Type} [Finite φ] (cls : Nat.Primes → φ) {x : φ → ℚ}
    {y : ℚ} (hx : ∀ f, x f ≠ 0) (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)| := by
  have hx' : (Function.support fun q : Nat.Primes =>
      (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)).Finite :=
    (Set.finite_iUnion fun f => w862778 (hx f)).subset fun q hq =>
      Set.mem_iUnion.2 ⟨cls q, fun h => hq (by simp [h])⟩
  have hy' : (Function.support fun q : Nat.Primes =>
      (padicValRat q y : ℝ) * Real.log (q : ℕ)).Finite :=
    (w862778 hy).subset fun q hq h => hq (by simp [h])
  have hsplit (q : Nat.Primes) : (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ) +
        (padicValRat q y : ℝ) * Real.log (q : ℕ) := by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [padicValRat.mul (hx _) hy]
    push_cast
    ring
  have w463900 := (w300523 hy).tsum_eq
  rw [tsum_eq_finsum hy'] at w463900
  rw [finsum_congr hsplit, finsum_add_distrib hx' hy', w463900]

end w403962
