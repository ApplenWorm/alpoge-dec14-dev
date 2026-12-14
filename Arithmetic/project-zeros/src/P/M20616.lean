module

public import P.M44321
public import P.M04411
public import P.M54875

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology NumberField


theorem w364145 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (w788793 a α) (Set.Ici 0) :=
  ⟨2, (w435656 ha ha' hα hα').lipschitzOnWith⟩

theorem w236946 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (w788793 a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [w214436 ha ha' hs, w585440 ha ha' hs,
    w032242 ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem w263815 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |w356871 a α (Real.log x') - w356871 a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (w873176 (x / p) / x - w873176 (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [w794095 ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem w652616 {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    w356871 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, w356871 (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (w788793 (a i) (α i)) := fun i =>
    w435656 (ha i) (ha' i) (hα i) (hα' i)
  unfold w356871
  rw [show w788793 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, w788793 (a i) (α i) v from
    funext fun v => w062300 s a α v]
  exact w919347 s (fun k => by fin_cases k <;> norm_num) hL ht

theorem w212802 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |w356871 a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨w356871 a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (w873176 (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have w846707 : 0 ≤ t := by linarith
  have w759487 := w794095 ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp w846707)
  rw [Real.log_one, Real.log_exp] at w759487
  have w082701 : ∑' p : Nat.Primes, a p * Real.log p * (w873176 (1 / p) / 1 -
      w873176 (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (w873176 (1 / n) / 1 -
        w873176 (rexp t / n) / rexp t)) else 0 := by
    rw [← w903547 hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (w873176 (1 / n) / 1 -
      w873176 (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (w873176 (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (w873176 (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [w082701, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at w759487
  have hS : w356871 a 0 t - (w356871 a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (w873176 (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (w873176 (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have w500833 : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := w565814            hy0 w500833 w846707
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have w350689 : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|w873176 (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) w846707) (Real.exp_pos _).le

end w883580
