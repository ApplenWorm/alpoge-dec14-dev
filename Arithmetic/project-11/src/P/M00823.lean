import P.M10611
import P.M39105
import P.M70076
import P.M09888
import P.M62953
import P.M17647
import P.M70179
import P.M27072
import P.M82995
import P.M64199
import P.M96308
import P.M57201
import P.M36400

noncomputable section
namespace w403962.w180618
open w439130 w439130.w180618
open NumberField w845435 w578840

theorem w415927 : w632277 :=
  w549000 w148654 w495891
    (w571678 w654141 w389273 (w542308 w389273) w495891 w374670)
    w146727 v796865 w762389

theorem w284285 : w209440 := by
  intro d δ K _ _ i G H hd hG w534596 hH P hP j
  obtain ⟨N, w168020, G', α, β, lam, hD, hS, w167635⟩ := w415927 δ K i G H hG w534596 hH
  rw [hd] at hS w167635
  have hT := w238596 (28 * δ ^ 9) N d K hd G' α β lam hD
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans w168020
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w152520 : 0 ≤ H := (w552000 _).trans (hH 0)
  have hL := w564298 K
  have w285423 : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (16 * 10 ^ 7 * d) + 2 * 200 + 2 ≤ 2 * 10 ^ 9 * d := by omega
  have hf : 10 * (31 * 10 ^ 14 * d) + 200 ≤ 4 * 10 ^ 16 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 9 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = f at hT hf
  generalize 4 * 10 ^ 16 * d = f' at hf ⊢
  have w896554 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ w896554 hsize e).trans_eq (pow_mul _ _ _).symm
  have hB := (pow_le_pow_left₀ w896554 hsize f).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS w167635
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' w167635
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hB w896554
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY hB ⊢
  rcases w167635 P hP j with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by linarith) (by linarith) (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX w152520 hL (pow_nonneg w896554 e) hY hB he hf
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity)))
      ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [w552000 t]) (by positivity)))

end w403962.w180618
