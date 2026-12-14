module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open w351061

namespace w344434

theorem w298393 (p : ℕ) [Fact p.Prime] :
    (Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} : ℝ) = (p : ℝ) ^ 2 - 1 := by
  have h1 : Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [h1, Nat.cast_sub h2]
  push_cast
  ring

theorem w433685 (p b d : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ b) (hd : 5 * b ≤ d) :
    p ^ 4 * (180 * b) ^ 2 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by
  have hsq : 25 * b ^ 2 ≤ d ^ 2 := by nlinarith
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hnum : 32400 * p ^ 4 ≤ 250000 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  have hc : 0 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  calc p ^ 4 * (180 * b) ^ 2 = 32400 * p ^ 4 * b ^ 2 := by ring
    _ ≤ 250000 * (p ^ 2 - 1) * p ^ 2 * b ^ 2 := by gcongr
    _ = 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * (25 * b ^ 2) := by ring
    _ ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by gcongr

end w344434

theorem w693809 : w555057 := by
  intro hC hF hD p _ Λ J hp hΛ w513829
  obtain ⟨S, x, hcard, h0, w081924, hmul, hdisj, hdiag⟩ := hF p J (by omega) w513829
  refine hC p Λ (w304081 J) _ S x (w396804 Λ {w022217 p}) hΛ h0 w081924 hmul hdisj
    (fun i => by rw [hdiag i]) ?_
  have hδ := hD p Λ hp hΛ
  rw [w344434.w298393, hcard]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hb : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have key := w344434.w433685 p _ ‖w396804 Λ {w022217 p}‖ hp2 hb
    (by rw [← mul_div_assoc]; exact hδ)
  rw [mul_div_assoc]
  push_cast
  linarith

end w387988.w875162.w457474
