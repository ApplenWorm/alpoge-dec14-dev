module
public import P.M76883

@[expose] public section

noncomputable section
namespace w439130.w979832.w424628

open w439130.V.w618655

namespace w913195

private theorem w188650 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)

private theorem v124077 {G : ℕ → ℕ} (hG : w767388 G) : id ≤ G := fun b => by
  have := w188650 hG b
  simp only [id]
  omega

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (v124077 hG) hij b

private theorem w709328 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) : G (2 * n + 2) ≤ G^[2] n := by
  have h : 2 * n + 2 ≤ G n := by
    refine le_trans ?_ (hG.2 n)
    calc 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [Function.iterate_succ_apply'] using hG.1 h

private theorem w753358 {G : ℕ → ℕ} (hG : w767388 G) (n : ℕ) :
    (44 * (n + 1)) ^ 7 ≤ G^[4] n := by
  set d := G^[2] n with hd
  have w110546 : n + 2 ≤ d := by
    have h1 := w188650 hG n
    have h2 : G^[1] n ≤ G^[2] n := w496146 hG (by norm_num) n
    simp only [Function.iterate_one] at h2
    omega
  have w469865 : 256 ≤ d := by
    have h1 : 2 ≤ G n := le_trans (by omega) (w188650 hG n)
    have h2 : G 2 ≤ G (G n) := hG.1 h1
    have h3 : (2 + 2) ^ (2 + 2) ≤ G 2 := hG.2 2
    simp only [hd, Function.iterate_succ_apply', Function.iterate_zero_apply] at *
    norm_num at h3
    omega
  have w626430 : (d + 2) ^ (d + 2) ≤ G^[3] n := by
    rw [Function.iterate_succ_apply']
    exact hG.2 d
  have w341115 : G^[3] n ≤ G^[4] n := w496146 hG (by norm_num) n
  set e := d + 2 with he
  have w971207 : 44 * (n + 1) ≤ e ^ 2 := by nlinarith
  calc (44 * (n + 1)) ^ 7 ≤ (e ^ 2) ^ 7 := Nat.pow_le_pow_left w971207 7
    _ = e ^ 14 := by rw [← pow_mul]
    _ ≤ e ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[4] n := le_trans w626430 w341115

private theorem w230112 (n : ℕ) : 28 * (n + 1) / Real.log 2 + 3 ≤ 44 * ((n : ℝ) + 1) := by
  have hl := Real.log_two_gt_d9
  have w308160 : (0 : ℝ) < Real.log 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 28 * ((n : ℝ) + 1) / Real.log 2 ≤ 41 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ w308160]
    nlinarith
  linarith

private theorem w600771 {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ G' n := by
  have hG := h.1
  set W := G^[4] n with hW
  have hM : G (2 * n + 2) ≤ W := le_trans (w709328 hG n) (w496146 hG (by norm_num) n)
  have hK : (44 * (n + 1)) ^ 7 ≤ W := w753358 hG n
  have h5 : G W = G^[5] n := (Function.iterate_succ_apply' G 4 n).symm
  calc (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ W * W := Nat.mul_le_mul hK hM
    _ ≤ (W + 2) ^ 2 := by nlinarith
    _ ≤ (W + 2) ^ (W + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G W := hG.2 W
    _ = G^[5] n := h5
    _ ≤ G^[99] n := w496146 hG (by norm_num) n
    _ ≤ G' n := h.2 n

end w913195

theorem w484953 : w913195 := by
  intro G G' h n
  have w671926 : (0 : ℝ) ≤ 28 * (n + 1) / Real.log 2 + 3 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hA := pow_le_pow_left₀ w671926 (w913195.w230112 n) 7
  have hN : (((44 * (n + 1)) ^ 7 * G (2 * n + 2) : ℕ) : ℝ) ≤ (G' n : ℝ) := by
    exact_mod_cast w913195.w600771 h n
  push_cast at hN
  calc (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ)
      ≤ (44 * ((n : ℝ) + 1)) ^ 7 * (G (2 * n + 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ ≤ G' n := hN

end w439130.w979832.w424628
