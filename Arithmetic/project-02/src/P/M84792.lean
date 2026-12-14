import Mathlib

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.w911996.w316206

theorem v614152 {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) (n : ℕ) : (x ^ n).order = n * x.order := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem w554210 {k : Type} [Field k] {g : ℕ} (hg : 0 < g) (B : Subalgebra k k⸨X⸩)
    (hB : ∀ x ∈ B, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0) (y z : k⸨X⸩) (hy : y ∈ B) (hz : z ∈ B)
    (hy0 : y ≠ 0) (w333658 : z ≠ 0) (hyo : -((2 * g : ℕ) : ℤ) < y.order)
    (c : k) (hc : c ≠ 0) (h : y ^ (2 * g + 1) = HahnSeries.C c * z ^ (2 * g)) :
    ∃ t : k, t ≠ 0 ∧ z = HahnSeries.C t := by
  have hneg : ∀ x ∈ B, x ≠ 0 → x.order ≤ 0 := by
    intro x hx hx0
    by_contra hpos
    exact hx0 (hB x hx fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  have hpo := hneg y hy hy0
  have w884245 := hneg z hz w333658
  have w472461 : ((2 * g + 1 : ℕ) : ℤ) * y.order = ((2 * g : ℕ) : ℤ) * z.order := by
    have := congrArg HahnSeries.order h
    rwa [v614152 hy0, HahnSeries.order_mul (HahnSeries.C_ne_zero hc) (pow_ne_zero _ w333658),
      HahnSeries.order_C, zero_add, v614152 w333658] at this
  push_cast at w472461 hyo
  have w101753 : (0 : ℤ) < g := by exact_mod_cast hg
  have w555689 : z.order = 0 := by
    have hp : y.order = 2 * g * (z.order - y.order) := by linarith
    rcases lt_trichotomy (z.order - y.order) 0 with hd | hd | hd
    · have : y.order ≤ -(2 * g) := by rw [hp]; nlinarith
      omega
    · rw [hd, mul_zero] at hp; omega
    · have : 2 * g ≤ y.order := by rw [hp]; nlinarith
      omega
  refine ⟨z.coeff 0, ?_, ?_⟩
  · have := HahnSeries.coeff_order_eq_zero.not.mpr w333658
    rwa [w555689] at this
  · have hC : HahnSeries.C (z.coeff 0) ∈ B := by
      simpa [HahnSeries.algebraMap_apply'] using B.algebraMap_mem (z.coeff 0)
    have hdiff := hB (z - HahnSeries.C (z.coeff 0)) (B.sub_mem hz hC) fun n hn => by
      rcases lt_or_eq_of_le hn with hn | hn
      · rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order (by omega), HahnSeries.C_apply]
        simp [hn.ne]
      · subst hn; simp [HahnSeries.C_apply]
    exact sub_eq_zero.mp hdiff

end w439130.w705092.w541206.w911996.w316206
