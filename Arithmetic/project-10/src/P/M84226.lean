module
public import P.M96580
public import P.M85175

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem w627280 {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, w924160 a (w598550 h i τ) = w924160 (fun n => a (h * n)) τ := by
  have w767044 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with w629573
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with w381514
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have w291673 : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [w381514, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have w167635 : ∀ i : ℕ, Function.Periodic.qParam 1 (w598550 h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, w679680 hh, w629573, w381514, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have w969259 : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have w713276 : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq w713276, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with w799495
  have hswap : ∑ i ∈ Finset.range h, w924160 a (w598550 h i τ) = ∑' n : ℕ, g n := by
    simp only [w924160, w944940, w167635]
    rw [← Summable.tsum_finsetSum (fun i _ => w794870 (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have w220495 : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [w220495, ← Finset.mul_sum, w969259, w799495]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [w799495, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [w924160, w944940]
  refine tsum_congr fun m => ?_
  simp only [w799495, dvd_mul_right, ite_true, ← w291673]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end w387988
