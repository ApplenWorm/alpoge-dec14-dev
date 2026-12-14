module

public import P.M46906
public import P.M74402

@[expose] public section

namespace w439130.V.v817492
open w439130.V.v748001

private theorem w949915 (N c n : ℕ) : w474531 N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [w474531, pow_zero]; omega
  | succ n ih =>
    rw [w474531, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem w781640 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ w522146 a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = w522146 a (N + c) := rfl

private theorem w174109 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) :
    w522146 a b ≤ G' b := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := h
  have w759487 : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (w350180 x)
  have w376869 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le w759487 8 b
  calc w522146 a b ≤ G b := w350180 b
    _ ≤ G (G^[8] b) := hmono w376869
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := w571671 b

theorem w305945 : w279314 := by
  intro a G G' h N c n hn
  exact ⟨w474531 N c n, (w949915 N c n).trans ((w781640 hn).trans
    (w174109 h _)), w439130.w966260.Loc.v686540.w699659 w953084 N c n⟩

end w439130.V.v817492

end
