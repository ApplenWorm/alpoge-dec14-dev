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
  have h0 := congrArg (· 0) hpq
  have h1 := congrArg (· 1) hpq
  simp only [v485645, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  have e1 : (p.1 : ℝ) = q.1 := by linarith
  have e2 : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem w413831 (p q : ℤ × ℤ) :
    dist (v485645 p) (v485645 q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [v485645, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Real.dist_eq, sq_abs]
  ring

theorem w027449 (p q : ℤ × ℤ) :
    dist (v485645 p) (v485645 q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  rw [w413831, Real.sqrt_le_iff]
  push_cast
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, h2]
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem w552378 {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (v485645 p) (v485645 q) ≤ m := by
  have e1 : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans e1
  rw [w413831, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

theorem w492752 {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (v485645 p) (v485645 q) = m := by
  have e1 : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [w413831, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), e1, e2,
    add_self_div_two, Real.sqrt_sq (Nat.cast_nonneg m)]

def w238639 (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem w416930 (hh : 0 < h) {t t' : ℤ} (w654578 : t ≤ t') : w238639 h s t ≤ w238639 h s t' := by
  unfold w238639
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem w860948 (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ w238639 h s t := by
  have : (0 : ℤ) ≤ s := by positivity
  exact Int.le_ediv_of_mul_le (by omega) (by linarith)

theorem w522611 (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : w238639 h s t ≤ m := by
  have : (s : ℤ) < h := by exact_mod_cast hs
  exact Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by omega) (show t + 2 * s < (m + 1) * (2 * h) by linarith))

theorem w126758 (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |w238639 h s t - w238639 h s (t + 2)| = 1 := by
  have e : ∀ s, w238639 h s (t + 2) = w238639 h (s + 1) t := fun s => by
    unfold w238639; congr 1; push_cast; ring
  have mono : ∀ s, w238639 h s t ≤ w238639 h (s + 1) t := fun s =>
    Int.ediv_le_ediv (by omega) (by push_cast; omega)
  rw [Finset.sum_congr rfl fun s _ => by
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono s))]]
  refine (Finset.sum_range_sub (fun s => w238639 h s t) h).trans ?_
  show w238639 h h t - w238639 h 0 t = 1
  unfold w238639
  rw [show t + 2 * (h : ℤ) = t + 1 * (2 * h) by ring, Int.add_mul_ediv_right _ _ (by omega)]
  simp

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (w238639 h s p.1, w238639 h s p.2)

def v155653 (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem v155653.w044953 (hh : 0 < h) {p q : ℤ × ℤ} (hpq : v155653 p q) :
    ∑ s ∈ range h, dist (v485645 (box h s p)) (v485645 (box h s q)) ≤ √2 / 2 := by
  refine (Finset.sum_le_sum fun s _ => w027449 _ _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Int.cast_sum, Finset.sum_add_distrib]
  rcases hpq with rfl | rfl <;> simp [box, w126758 hh]

theorem w083346 (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, v155653 (p w) (q w) ∨ v155653 (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (v485645 (box h s (p w))) (v485645 (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have key : ∑ s ∈ range h, ∑ w, load w * dist (v485645 (box h s (p w))) (v485645 (box h s (q w)))
      ≤ ∑ s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    rw [Finset.sum_comm, Finset.sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ ∑ w, load w * (√2 / 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hl w)
          rcases hpq w with h' | h'
          · exact h'.w044953 hh
          · simpa only [dist_comm] using h'.w044953 hh
      _ = h * (√2 / (2 * h) * ∑ w, load w) := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') key
  exact ⟨s, mem_range.1 hs, hle⟩

end w631022

end w080086

end w357961
