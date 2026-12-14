import P.M86714
import P.M49544

namespace w439130.v447140

def w121076 (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem w793198 (f : Polynomial ℤ) : 0 ≤ Real.log (v804937 f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [v804937, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem w363436 {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : w066673 C) :
    w066673 C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := w793198 f
    have h₂ : 0 ≤ w990363 S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem w261784 (d t : ℕ) : D.w363232.Poly (d + t) 30 (w886195 (w591814 (d + 2) t) (d + 2) (w149115 t) + 1) := by
  have w463900 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.w363232.Poly (d + t) 1 d := by rw [D.w363232.Poly, pow_one]; omega
  have ht : D.w363232.Poly (d + t) 1 t := by rw [D.w363232.Poly, pow_one]; omega
  have hl : D.w363232.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.w363232.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta w886195 w591814 w149115
  apply D.w363232.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.w363232.Poly.add | apply D.w363232.Poly.mul | apply D.w363232.Poly.v121055
        | apply D.w363232.Poly.pow | apply D.w363232.w623612.add | apply D.w363232.w623612.mul | apply D.w363232.w623612.v121055
        | apply D.w363232.w623612.pow | apply D.w363232.Poly.w986759
        | exact D.w363232.Poly.const 1 (by decide) | exact D.w363232.Poly.const 3 (by decide)
        | exact D.w363232.Poly.const 5 (by decide)
  decide

theorem w460085 (d t : ℕ) : 2 ^ (2 * (w591814 (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (w591814 (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : w591814 (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold w591814; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem w748045 (d t : ℕ) : D.w363232.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (w858573 (2 * (w591814 (d + 2) t - 1)) (w886195 (w591814 (d + 2) t) (d + 2) (w149115 t))) := by
  rw [D.w363232.Poly, w858573]
  exact (((Nat.pow_le_pow_left (w261784 d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (w460085 d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem w757078 (d t : ℕ) : w591566 (w617737 v823908.v088870) d t ≤ w121076 d t := by
  have w463900 : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have w298783 := w748045 d t
  show D.w363232.w623612 ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz w298783 ⊢
  have hd : D.w363232.Poly z 1 d := by rw [D.w363232.Poly, pow_one]; omega
  have ht : D.w363232.Poly z 1 t := by rw [D.w363232.Poly, pow_one]; omega
  have hl : D.w363232.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.w363232.Poly, pow_one]; omega
  delta w591566 w617737 w836684 w283155 v823908.v088870 w117626 w581183 w210011
  generalize w858573 (2 * (w591814 (d + 2) t - 1)) (w886195 (w591814 (d + 2) t) (d + 2) (w149115 t)) = m at w298783 ⊢
  delta w356611 w886195 w298934 w772693 w591814 w149115
  apply D.w363232.w623612.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.w363232.Poly.add | apply D.w363232.Poly.mul | apply D.w363232.Poly.v121055
        | apply D.w363232.Poly.pow | apply D.w363232.w623612.add | apply D.w363232.w623612.mul | apply D.w363232.w623612.v121055
        | apply D.w363232.w623612.pow | apply D.w363232.Poly.w986759
        | exact D.w363232.Poly.const 1 (by decide) | exact D.w363232.Poly.const 3 (by decide)
        | exact D.w363232.Poly.const 5 (by decide)
  decide

theorem w079463 : w066673 w121076 :=
  w363436 (fun d t _ => w757078 d t) (w925279 v823908.w488247).2.2.2.1

end w439130.v447140
