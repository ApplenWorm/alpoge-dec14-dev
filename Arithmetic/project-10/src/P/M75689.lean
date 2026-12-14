module

public import P.M87689

@[expose] public section

open Finset

namespace w357961

namespace w080086

namespace w631022

noncomputable def v485645 (p : ℤ × ℤ) : v297605 := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem w947601 : Function.Injective v485645 := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : v297605 => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : v297605 => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem w413831 (p q : ℤ × ℤ) :
    dist (v485645 p) (v485645 q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [v485645, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem w027449 (p q : ℤ × ℤ) :
    dist (v485645 p) (v485645 q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [w413831, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem w552378 {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (v485645 p) (v485645 q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [w413831, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem w492752 {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (v485645 p) (v485645 q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [w413831, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def w238639 (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem w416930 (hh : 0 < h) {t t' : ℤ} (w654578 : t ≤ t') : w238639 h s t ≤ w238639 h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem w860948 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ w238639 h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem w522611 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : w238639 h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem w126758 (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |w238639 h s t - w238639 h s (t + 2)| = 1 := by
  have w424931 (s : ℕ) : |w238639 h s t - w238639 h s (t + 2)| = w238639 h (s + 1) t - w238639 h s t := by
    have e : w238639 h s (t + 2) = w238639 h (s + 1) t := by
      unfold w238639
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (w416930 hh (by omega))), e]
  have hlast : w238639 h h t = w238639 h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [w238639] using this
  rw [sum_congr rfl fun s _ => w424931 s, sum_range_sub fun s => w238639 h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (w238639 h s p.1, w238639 h s p.2)

def v155653 (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem v155653.w044953 (hh : 0 < h) {p q : ℤ × ℤ} (hpq : v155653 p q) :
    ∑ s ∈ range h, dist (v485645 (box h s p)) (v485645 (box h s q)) ≤ √2 / 2 := by
  have w469651 : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using w126758 hh _
  refine (sum_le_sum fun s _ => w027449 _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, w469651, Int.cast_one, mul_one]

theorem w083346 (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, v155653 (p w) (q w) ∨ v155653 (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (v485645 (box h s (p w))) (v485645 (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have w850081 (w : W) : ∑ s ∈ range h, dist (v485645 (box h s (p w))) (v485645 (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.w044953 hh
    · simpa only [dist_comm] using hw.w044953 hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (v485645 (box h s (p w))) (v485645 (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (v485645 (box h s (p w))) (v485645 (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (w850081 w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end w631022

end w080086

end w357961
