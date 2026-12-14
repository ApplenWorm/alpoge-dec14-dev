import P.M06739
import P.M84801
import P.M44555
import P.M94362
import P.M52044
import P.M60051

namespace w595962

open Finset

open private w352552 w344210 from P.M84801

private theorem w303138 (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem w544855.w948751.w334475 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (w290733 : w313156.w299671 e C)
    {g k t : ℕ} {X : w544855 g k ⊤} (ht : g + k ≤ t) (h : X.w948751 (w910182 e t)) :
    X.v144756.encard ≤ w039954 e C t := by
  have w376869 : 8 ∣ 2 * w493923 g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.v900834 w290733 (w703340 le_rfl ((by norm_num : 4 ∣ 8).trans w376869))
    (by rw [w493923]; positivity) w376869 (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (w303138 _ ht)
    exact le_rfl
  · unfold w039954
    refine le_trans ?_ (w303138 _ ht)
    exact le_rfl

theorem w810441 : w613680 := by
  intro e C w290733 g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := w427315 A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := w422864 _ Γ X i₀
  have hG : 8 * w807688.dim A * Γ.index ≤ 8 * g * w826592 (g + d) := by gcongr
  have bound := w352552 w677468 (c := fun t => (w486558 (t + w910182 e t)).factorial)
    (B := w039954 e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (w544855.w948751.w334475 w290733 ht) (X.w300059 (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(w344210 A).trans k, k⟩

end w595962
