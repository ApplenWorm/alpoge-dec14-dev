module
public import P.M54818

@[expose] public section

noncomputable section
namespace w439130.w979832.w552837
open UnitAddTorus MeasureTheory w439130.w979832.w483981

namespace w822739

theorem w269061 (d n : ℕ) : w271733 d n (fun _ => 1) = (w141157 d n).card := by
  simp [w271733]

theorem w686715 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : w783953 K)
    (hS : w328607) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((w141157 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [w269061] at h2
  set N : ℝ := ((w141157 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * w075430 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem w750810 {K : ℝ → ℝ} (hE : w783953 K) (h4 : w136842) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖w289890 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2 := by
  have h : (fun t => ‖w289890 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖w289890 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖w289890 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem w713612 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : w783953 K)
    (hS : w328607) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((w141157 4 n).card : ℝ) * w271733 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        w271733 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (w141157 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ w271733 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((w141157 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((w141157 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((w141157 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (w686715 hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end w822739

open w822739 in
theorem w971489 (h4 : w136842) (hS : w328607) (hP : w220665) : w822739 := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (w141157 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ w271733 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have w763817 := hK ε hε
  have w513829 : 0 ≤ K ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg w763817 (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have w826132 : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have w520934 : w271733 4 n a ^ ((p - 4) / 2) * w271733 4 n a ^ 2 = w271733 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖w289890 4 n a t‖ ^ p
      ≤ (((w141157 4 n).card : ℝ) * w271733 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖w289890 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((w141157 4 n).card : ℝ) * w271733 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (w750810 hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          w271733 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * w271733 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (w713612 hK hE hS hp hε hn a) w513829
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (w271733 4 n a ^ ((p - 4) / 2) * w271733 4 n a ^ 2) := by ring
    _ = _ := by rw [w826132, w520934]

end w439130.w979832.w552837
