import P.M53953
import P.M67842

noncomputable section

namespace w439130.v917244
namespace w003485

open MvPolynomial Matrix w439130.V w439130.V.w618655 w439130.v262029.w374723.Field.v155653

theorem w120621 (N : ℕ) : w214750.v296260 ((Finset.range (N + 1)).subtype Nat.Prime) ≤ (N + 1) * N := by
  unfold w214750.v296260
  calc ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, Real.log ((q : ℕ) : ℝ)
      ≤ ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, (N : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have w419551 : (q : ℕ) ≤ N := by
          have h := Finset.mem_subtype.1 hq
          rw [Finset.mem_range] at h
          omega
        have w190203 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
        have w318476 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast w419551
        linarith [Real.log_le_sub_one_of_pos w190203]
    _ = ((Finset.range (N + 1)).subtype Nat.Prime).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * N := by
        have h : ((Finset.range (N + 1)).subtype Nat.Prime).card ≤ N + 1 := by
          rw [Finset.card_subtype]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h' : (((Finset.range (N + 1)).subtype Nat.Prime).card : ℝ) ≤ N + 1 := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)

theorem w258353 {J A : ℝ} {g g₂ : ℕ} (hg : g + 1 ≤ g₂) (w671926 : 0 ≤ A)
    (hA : ((g + 1) * (g + 2) : ℝ) * A ≤ J) : A + J / (g₂ + 1) ≤ J / (g + 1) := by
  have w513829 : 0 ≤ J := le_trans (by positivity) hA
  have hg' : ((g + 1 : ℕ) : ℝ) ≤ g₂ := by exact_mod_cast hg
  push_cast at hg'
  have h1 : J / (g₂ + 1) ≤ J / (g + 2) := div_le_div_of_nonneg_left w513829 (by positivity) (by linarith)
  have h2 : A ≤ J / ((g + 1) * (g + 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_comm (((g : ℝ) + 1) * (g + 2)) A]
  have h3 : J / (g + 1) = J / (g + 2) + J / ((g + 1) * (g + 2)) := by
    field_simp
    ring
  linarith

theorem v339440 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' N c : ℕ} (hg : g ≤ g') (hN : N ≤ G^[3] g)
    (hc : c ≤ G^[3] g) : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G' g' := by
  have hG := hL.1
  have h0 : g + 3 ≤ G^[3] g := hG.w877084 3 g
  have h1 : N + 1 ≤ G^[4] g := hG.v707039 hN (by omega)
  have h2 : (N + 1) * N ≤ G^[5] g := hG.v904578 h1 (hG.up hN (by norm_num))
  have h3 : 2 * N ≤ G^[4] g := by rw [two_mul]; exact hG.v707039 hN hN
  have h4 : (N + 1) * N + 2 * N ≤ G^[6] g := hG.v707039 h2 (hG.up h3 (by norm_num))
  have h5 : (N + 1) * N + 2 * N + c ≤ G^[7] g := hG.v707039 h4 (hG.up hc (by norm_num))
  have w911673 : (g + 1) * (g + 2) ≤ G^[4] g := hG.v904578 (by omega) (by omega)
  have h7 : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G^[8] g := hG.v904578 (hG.up w911673 (by norm_num)) h5
  exact hL.le (h7.trans (hG.w324033 le_rfl hg)) (by norm_num)

end w003485
end w439130.v917244
