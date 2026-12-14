import P.M77963
import P.M93026
import P.M68622
import P.M58693
import P.M07667
import P.M63649
import P.M14512

set_option autoImplicit false
noncomputable section
namespace w399838.w276988
open Matrix

theorem w711816 {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := w399838.N.w641148 m
  omega
theorem w129206 {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : w299695.E k R ≤ A 1 R :=
  (w299695.G.w671346 (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (w711816 h))
theorem w372219 {n R : ℕ} (hR : w524132 R) (hn : n ≤ R) : w810138.N.v040221 n ≤ A 1 R := by
  have := w299695.G.w517979 (R := R) (g := n) hR hn
  have := w129206 (k := 1) (R := R) (by unfold w524132 at hR; omega) (by norm_num)
  omega
theorem w003207 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : w810138.w654877 c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    w810138.w654877 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem w993895 : w548387 := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := w399838.W.w410811 w810138.N.w518396 w810138.w465531 n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have w575353 : (0 : ℝ) < w810138.N.v040221 n := by exact_mod_cast w810138.N.w546157 n
  have r1 : (w810138.N.v040221 n : ℝ) ≤ A 1 R := by exact_mod_cast w372219 hR hn
  exact ⟨P, χ, w003207 w (by positivity) (one_div_le_one_div_of_le w575353 r1)⟩

end w399838.w276988
