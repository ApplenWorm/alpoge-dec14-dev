module

public import P.M47342
import P.M24916
import P.M86432
import P.M26432

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961
namespace w272062
open w903466 v746865 w904492
variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w975951 (hp : IsCoprime p.1 p.2) : d.D (E.v565840.v892529 (v385319 p)) =
    ∑ j ∈ Finset.range (2 * E.w492462), -d.deg ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j)) := by
  have h0 := v141600 ℚ hp
  rw [← d.w115126, d.w431786 (y := E.v565840.v892529 (v385319 p)) _ (w696187 _ E.fin h0) (E.w093978 h0),
    w982506.w988747 E.w492462 fun a => d.w733565 (v001272.triv A) ((E.v565840.v892529 (v385319 p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.w772610]

theorem w999721 (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : v035323 E P) :
    dist (A.w420401 P (E.v565840.v892529 (v385319 p))) (E'.1.v565840.v892529 (p.1, p.2)) ^ 2 ≤
      4 * E.w492462 * ∑ j ∈ Finset.range (2 * E.w492462),
        w919496.v560712 (A.red P ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j)))
          ((E'.1.v565840.v892529 (p.1, p.2)).step (E.w492462 - j)) := by
  set x := A.w420401 P (E.v565840.v892529 (v385319 p))
  set y := E'.1.v565840.v892529 (p.1, p.2)
  have hx : w510657 x 1 E.w492462 := w103714 P (w438137.2 (E.w093978 (v141600 ℚ hp)))
  have hy : w510657 y 1 E.w492462 := w359437 E E' ▸ w438137.2 (E'.1.w093978 (v141600 _ hp))
  have mean : x.v463997 = y.v463997 := by
    rw [v746865.w194888, E.w818702 (p := v385319 p) (v141600 ℚ hp),
      E'.1.w818702 (v141600 _ hp)]
    simp only [E'.2.2.1, v746865.w194888]
  have int := w095602 one_pos (r := E.w492462) (f := fun a => w919496.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.w694196.low a (by linarith), hy.w694196.low a (by linarith), w919496.rel])
    (fun a ha => by
      simp [hx.w694196.high a (by linarith), hy.w694196.high a (by linarith), w919496.rel])
  have key := (w560912.w542077 hx.w694196 hy.w694196).1
  simp only [w560912.w349975 mean, int, one_mul, mul_one] at key
  rw [w982506.w988747 E.w492462 fun a => w919496.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.w492462 * 2 = 4 * E.w492462 by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => w919496.w387477 _ _) (by positivity))

theorem w991492 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.w492462 * v538031 d E C₀ p) ≤ d.w387067 C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.w285291 (E.fin v)
  have hh := w552000 p
  have hR : 0 ≤ (E.w492462 : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.w492462 + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have w706792 : Real.log (2 * E.H * E.w492462) ≤ Real.log (2 * E.H * (E.w492462 + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.w492462)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.w492462 : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [v538031, v929462, v622112.w387067]
  nlinarith [mul_le_mul_of_nonneg_left w706792 (by positivity : 0 ≤ C₀ * E.w492462 ^ 3 * (2 * E.w492462 + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem w694178 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (w868153 : d.w755707 C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.v565840.v892529 (v385319 p)) ≤ d.w387067 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.w387067 C E p) ∧
      ∀ P (E' : v999155 (A.res P).M k), E.w540751 P E' →
        dist (A.w420401 P (E.v565840.v892529 (v385319 p))) (E'.v565840.v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.w492462 then (w517507 d E w868153 hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.w492462), w324360 d ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j))
      (fun P (E' : v035323 E P) => (E'.1.v565840.v892529 (p.1, p.2)).step (E.w492462 - j)) (ε j) (v538031 d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (w517507 d E w868153 hp hj).choose_spec
  have total := w991492 d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.w492462), v538031 d E C₀ p = 2 * E.w492462 * v538031 d E C₀ p := by simp
  have hD : d.D (E.v565840.v892529 (v385319 p)) ≤ 2 * E.w492462 * v538031 d E C₀ p :=
    w975951 d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).w572946
  have w341762 : 0 ≤ d.D (E.v565840.v892529 (v385319 p)) := d.w285291 (w696187 _ E.fin (v141600 ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.w492462), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' w745764 => (w999721 E hp ⟨E', w745764⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.w492462), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).v812981 s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).w305471 P ⟨E', w745764⟩) (by positivity)

end w272062
end w357961
