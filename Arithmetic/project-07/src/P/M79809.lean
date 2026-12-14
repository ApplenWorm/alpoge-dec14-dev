module

public import P.M96912
import P.M46334
import P.M49236

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w805659
open w351061 NumberField Height MvPolynomial Module Finset

private theorem w846036 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) :
    (b + 1) * G b + 1 ≤ G' b := by
  have w759487 : id ≤ G := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  have hb : b + 2 ≤ G b := (Nat.le_self_pow (by omega) _).trans (h.1.2 b)
  calc (b + 1) * G b + 1 ≤ (G b + 2) ^ 2 := by nlinarith
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G b) := h.1.2 (G b)
    _ ≤ G^[97] (G^[2] b) := Function.id_le_iterate_of_id_le w759487 97 _
    _ = G^[99] b := (Function.iterate_add_apply G 97 2 b).symm
    _ ≤ G' b := h.2 b

theorem w632517 : w229476 := by
  intro G G' hG hq g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  set p := R.map (aeval w).toRingHom
  have hcoeff (i : ℕ) : p.coeff i = aeval w (R.coeff i) := Polynomial.coeff_map _ i
  have hp0 : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hlc : aeval w (R.coeff p.natDegree) ≠ 0 := by
    rw [← hcoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  set N := p.natDegree
  set c : ℕ → F := fun i => aeval w (R.coeff i) / aeval w (R.coeff N)
  have hc : c N = 1 := div_self hlc
  have w432456 : ∑ i ∈ range (N + 1), c i * x ^ i = 0 := by
    have h : p.eval x = 0 := by rwa [Polynomial.eval_map]
    simp only [c, div_mul_eq_mul_div, ← sum_div, ← hcoeff]
    rw [← Polynomial.eval_eq_sum_range, h, zero_div]
  set S := ∑ l, ht (w l)
  have hS : 0 ≤ S := sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w502249 (i : ℕ) : logHeight₁ (c i) ≤ finrank ℚ F * (G g * (1 + S)) := by
    have h := hq g F τ w (c i) ⟨R.coeff i, R.coeff N, hR.2 i, hR.2 N, hlc, mul_div_cancel₀ _ hlc⟩
    rwa [ht, div_le_iff₀ hd, mul_comm] at h
  have hsum : ∑ e : Fin (N + 1), logHeight₁ (c e) ≤ (g + 1) * (finrank ℚ F * (G g * (1 + S))) :=
    calc ∑ e : Fin (N + 1), logHeight₁ (c e) ≤ ∑ _e : Fin (N + 1), finrank ℚ F * (G g * (1 + S)) :=
          sum_le_sum fun e _ => w502249 e
      _ = (N + 1) * (finrank ℚ F * (G g * (1 + S))) := by simp
      _ ≤ _ := by
          gcongr
          exact_mod_cast Polynomial.natDegree_map_le.trans hR.1
  have hx' := (v992012.w043190 hc w432456).trans
    (add_le_add ((v992012.w243799 _).trans hsum) le_rfl)
  have hK : ((g + 1) * G g + 1 : ℝ) ≤ G' g := by exact_mod_cast w846036 hG g
  have w463900 : Real.log 2 ≤ 1 + S := by linarith [Real.log_two_lt_d9]
  rw [ht, div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + S) hd.le),
    mul_le_mul_of_nonneg_left w463900 hd.le]

end w439130.V.w618655.w805659
