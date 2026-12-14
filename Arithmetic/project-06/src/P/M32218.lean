import P.M05927
import P.M48751

namespace w439130.w335420.w966685
open w439130.V.w121505

theorem w136259 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  rcases n with _ | n
  · simp
  · have h : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem w358255 (g : ℕ) : w953988 g ≤ v301926 g := by
  have h : w953988 g < 2 ^ w953988 g := Nat.lt_two_pow_self
  show w953988 g ≤ 2 ^ (w953988 g + 1)
  rw [pow_succ]
  omega

theorem w091335 (g : ℕ) : (v538031 g + w353121 (g + 1) 2) ^ 2 ≤ w953988 g := by
  show _ ≤ 2 ^ 2 ^ (v538031 g + w353121 (g + 1) 2)
  generalize v538031 g + w353121 (g + 1) 2 = U
  have h1 : U ≤ 2 ^ U := Nat.lt_two_pow_self.le
  calc U ^ 2 ≤ (2 ^ U) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (U * 2) := (pow_mul 2 U 2).symm
    _ ≤ 2 ^ 2 ^ U := Nat.pow_le_pow_right two_pos (by have := w136259 U; omega)

theorem w136826 (g : ℕ) : g + 1 + w353121 (g + 1) 4 ≤ v301926 g ∧ v538031 g + w353121 (g + 1) 3 ≤ v301926 g ∧
    g + 2 + w353121 (g + 1) 1 + w353121 (g + 1) 1 ≤ v301926 g ∧ g + 1 + w353121 (g + 1) 1 ≤ v538031 g := by
  have hU := (w091335 g).trans (w358255 g)
  have hc : ∀ k, w353121 (g + 1) k = (1000 * (g + 2)) ^ k := fun k => rfl
  have hl : v538031 g = 10 ^ 10 * (g + 2) ^ 2 := rfl
  rw [hc, hl] at hU
  rw [hc, hc, hc, hl]
  rw [pow_one]
  generalize v301926 g = r at hU
  generalize hx : g + 2 = x at hU ⊢
  have hd : g + 1 + 1000 * x ≤ 10 ^ 10 * x ^ 2 :=
    calc g + 1 + 1000 * x ≤ 1001 * x := by omega
      _ ≤ 10 ^ 10 * x := Nat.mul_le_mul_right x (by norm_num)
      _ ≤ 10 ^ 10 * x ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero x)
  have hq : x ≤ 10 ^ 10 * x ^ 2 := by omega
  have w341115 : (1000 * x) ^ 3 ≤ (1000 * x) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w428469 : 1000 * x ≤ (1000 * x) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h4 : (1000 * x) ^ 4 = ((1000 * x) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4] at w341115 ⊢
  generalize (1000 * x) ^ 3 = w042049 at w341115 ⊢
  generalize (1000 * x) ^ 2 = p at w428469 w341115 hU ⊢
  generalize 10 ^ 10 * x ^ 2 = q at hq hd hU ⊢
  generalize 1000 * x = y at w428469 hd ⊢
  have hsq : (q + p) ^ 2 = q * q + 2 * (q * p) + p * p := by ring
  have w985840 : q ≤ q * q := Nat.le_mul_self q
  have hpq : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
  rw [sq] at w341115
  rw [hsq] at hU
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [sq]; linarith
  · linarith
  · linarith

theorem w493134 {g m : ℕ} (hm : m ≤ g) : (size (v538031 g) + 2) ^ (m + 3) ≤ w953988 g := by
  have hc : g + 3 ≤ w353121 (g + 1) 2 :=
    calc g + 3 ≤ 1000 * (g + 1 + 1) := by omega
      _ ≤ (1000 * (g + 1 + 1)) ^ 2 := Nat.le_self_pow two_ne_zero _
  have w009678 := w136259 (w353121 (g + 1) 2)
  show (2 ^ 2 ^ v538031 g + 2) ^ (m + 3) ≤ 2 ^ 2 ^ (v538031 g + w353121 (g + 1) 2)
  generalize w353121 (g + 1) 2 = c at hc w009678
  generalize v538031 g = L
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hS : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos hL
    rw [pow_succ]
    omega
  calc (2 ^ 2 ^ L + 2) ^ (m + 3) ≤ (2 ^ (2 ^ L + 1)) ^ (m + 3) := Nat.pow_le_pow_left hS _
    _ = 2 ^ ((2 ^ L + 1) * (m + 3)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ (L + c) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [pow_add]
      calc (2 ^ L + 1) * (m + 3) ≤ (2 * 2 ^ L) * (g + 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ L * (2 * (g + 3)) := by ring
        _ ≤ 2 ^ L * 2 ^ c := Nat.mul_le_mul_left _ (by omega)

theorem w597243 (g n : ℕ) : w953988 g ≤ w362116 g n := Nat.le_add_right _ _

theorem w893206 (g n : ℕ) : 2 ^ (v538031 g + w353121 (g + 1) 2) ≤ w362116 g n := by
  have h : 2 ^ (v538031 g + w353121 (g + 1) 2) < 2 ^ 2 ^ (v538031 g + w353121 (g + 1) 2) := Nat.lt_two_pow_self
  exact h.le.trans (w597243 g n)

theorem w749680 (g : ℕ) : g ≤ size (v538031 g) := by
  have h := (w136826 g).2.2.2
  exact (show g ≤ v538031 g by omega).trans (v986156 _)

theorem w133272 {g s x : ℕ} (hs : s ≤ g) (hx : x ≤ 2 ^ w953988 g) : s + x ≤ v301926 g := by
  have h1 := (w136826 g).2.2.2
  have h2 := w091335 g
  have h3 : v538031 g ≤ (v538031 g + w353121 (g + 1) 2) ^ 2 :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)
  have h4 : w953988 g < 2 ^ w953988 g := Nat.lt_two_pow_self
  show s + x ≤ 2 ^ (w953988 g + 1)
  rw [pow_succ]
  omega

theorem w672203 {g s m : ℕ} (hs : s ≤ g) (hm : m ≤ g) : s + s ^ m ≤ v301926 g := by
  refine w133272 hs ?_
  have hg := w749680 g
  calc s ^ m ≤ (size (v538031 g) + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    _ ≤ (size (v538031 g) + 2) ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ w953988 g := w493134 hm
    _ ≤ 2 ^ w953988 g := Nat.lt_two_pow_self.le

theorem w161788 (g n : ℕ) : (n + 1) * size (g + 1 + w353121 (g + 1) 3) ≤ 2 ^ w362116 g n := by
  have hA : g + 1 + w353121 (g + 1) 3 ≤ 2 ^ (v538031 g + w353121 (g + 1) 2) := by
    have hU : 3003 * (g + 2) ≤ v538031 g + w353121 (g + 1) 2 := by
      show 3003 * (g + 2) ≤ 10 ^ 10 * (g + 2) ^ 2 + (1000 * (g + 2)) ^ 2
      generalize g + 2 = x
      have h2 : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
      ring_nf
      omega
    calc g + 1 + w353121 (g + 1) 3 ≤ (1001 * (g + 2)) ^ 3 := by
          show g + 1 + (1000 * (g + 2)) ^ 3 ≤ _
          generalize hx : g + 2 = x
          have h3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
          ring_nf
          omega
      _ ≤ (2 ^ (1001 * (g + 2))) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (1001 * (g + 2) * 3) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (v538031 g + w353121 (g + 1) 2) :=
        Nat.pow_le_pow_right two_pos (by rw [show 1001 * (g + 2) * 3 = 3003 * (g + 2) by ring]; exact hU)
  have hn : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs : size (g + 1 + w353121 (g + 1) 3) ≤ 2 ^ w953988 g := by
    show 2 ^ 2 ^ (g + 1 + w353121 (g + 1) 3) ≤ 2 ^ 2 ^ 2 ^ (v538031 g + w353121 (g + 1) 2)
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hA)
  show _ ≤ 2 ^ (w953988 g + (Nat.log 2 (n + 1) + 1))
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul hs hn.le

end w439130.w335420.w966685
