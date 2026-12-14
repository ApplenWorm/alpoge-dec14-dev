import P.M90715
import P.M82744
import P.M80576
import P.M88327
import P.M57288

namespace w595962

open w242173.K Matrix Complex

theorem w148074 (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (w493923 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (w493923 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [w493923, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have w586492 : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem w561484 (g : ℕ) : w769579 (w493923 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | v354052 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = w090844 Ω := by simp [trace, w090844]
  refine ⟨fun Ω h => h.w499241, fun Ω h => w453894 h, fun Ω h x => ?_, fun r =>
    ⟨_, w256963 g r, fun Ω h => h.1.w499241, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.w801792 le_rfl, ⟨1 / (2 * (w493923 g : ℝ) ^ g), _, _, _, ?_,
      w148074 g, fun Ω h => ⟨fun a => ?_, v422919 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.w233724 ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z w512847 k => h.w752385 le_rfl w512847 k⟩
  · have := h.v834982 x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [w463381, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold w493923
    positivity
  · refine (h.w064698 le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold w493923; positivity)]

theorem v579139 : v760493 :=
  ⟨w493923, fun g => 4 * (g + 1).factorial, by unfold w493923; fun_prop, by fun_prop, fun g =>
    ⟨by unfold w493923; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, w561484 g⟩⟩

end w595962
