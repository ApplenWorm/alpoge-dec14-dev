module
public import P.M37832

@[expose] public section

namespace w439130.w859866.w451509

open Polynomial w439130.w859866

namespace w267550

theorem w140158 (r A : ℕ) : w042680 r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold w042680
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem w423561 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < w042680 r (A : ℝ) := by
  rw [w140158]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem w842114 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : w042680 r (A : ℝ) ≤ 1 / 2 := by
  rw [w140158]
  have w376869 : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have w820765 : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast w376869
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end w267550

open w267550 in
theorem w586170 (hS : w027537) (h3 : w486144) (hW : w211900) : w267550 := by
  intro f H A hsep hr hH hL X
  have hC := hW (w676905 f) (w042680 f.natDegree (A : ℝ)) (2 * H + 2) (w494302 f.natDegree H A)
    (w423561 hr A) (w842114 hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [w140158] at hC
  exact hC

end w439130.w859866.w451509
