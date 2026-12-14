module

public import P.M87273

public section

namespace w439130.V.w121505.v126221

namespace w735583

theorem w980114 {M z D e t : ℕ} (hM : 2 ≤ M) (hz : z ≤ M ^ 2 ^ e) (hD : D ≤ 2 ^ 2 ^ t) :
    4 * z ^ D ≤ M ^ 2 ^ (e + 2 ^ t + 1) := by
  have hM1 : 1 ≤ M := by omega
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have w201816 : z ^ D ≤ M ^ 2 ^ (e + 2 ^ t) :=
    calc z ^ D ≤ (M ^ 2 ^ e) ^ D := Nat.pow_le_pow_left hz D
      _ = M ^ (2 ^ e * D) := (pow_mul M _ _).symm
      _ ≤ M ^ (2 ^ e * 2 ^ 2 ^ t) := Nat.pow_le_pow_right hM1 (Nat.mul_le_mul_left _ hD)
      _ = M ^ 2 ^ (e + 2 ^ t) := by rw [pow_add]
  have htwo : 2 ≤ 2 ^ (e + 2 ^ t) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (e + 2 ^ t) := Nat.pow_le_pow_right two_pos (by have := Nat.two_pow_pos t; omega)
  have w354342 : 2 + 2 ^ (e + 2 ^ t) ≤ 2 ^ (e + 2 ^ t + 1) := by rw [pow_succ]; omega
  calc 4 * z ^ D ≤ M ^ 2 * M ^ 2 ^ (e + 2 ^ t) := Nat.mul_le_mul h4 w201816
    _ = M ^ (2 + 2 ^ (e + 2 ^ t)) := (pow_add M _ _).symm
    _ ≤ M ^ 2 ^ (e + 2 ^ t + 1) := Nat.pow_le_pow_right hM1 w354342

theorem w208898 (w397415 : w625484) {a A L : ℕ} (hA : w353121 a 3 ≤ A) (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) :
    v538031 a A L i ≤ v538031 a A L j :=
  monotone_nat_of_le_succ (fun k => (w397415 a A L k hA hL).2.1) hij

theorem w489802 (a A L m n : ℕ) : ∀ k, m + 1 ≤ w724437 a A L m n k
  | 0 => le_rfl
  | k + 1 => by
    have ih := w489802 a A L m n k
    have hs : size (A * (v538031 a A L (n - k) + w353121 a 1)) ≠ 0 := by unfold size; positivity
    rw [w724437]
    calc m + 1 ≤ w724437 a A L m n k + 2 := by omega
      _ ≤ (w724437 a A L m n k + 2) ^ size (A * (v538031 a A L (n - k) + w353121 a 1)) := Nat.le_self_pow hs _
      _ ≤ 2 * (w724437 a A L m n k + 2) ^ size (A * (v538031 a A L (n - k) + w353121 a 1)) :=
        Nat.le_mul_of_pos_left _ two_pos

theorem w053370 {a A L m n t : ℕ}
    (hD : ∀ k ≤ n, size (A * (v538031 a A L k + w353121 a 1)) ≤ 2 ^ 2 ^ t) :
    ∀ k ≤ n, w724437 a A L m n k + 2 ≤ (m + 2) ^ 2 ^ (1 + k * (2 ^ t + 1))
  | 0, _ => by
    simp only [w724437, zero_mul, add_zero, pow_one]
    nlinarith
  | k + 1, hk => by
    have ih := w053370 (m := m) hD k (by omega)
    have key := w980114 (M := m + 2) (by omega) ih (hD (n - k) (by omega))
    have hpos : 1 ≤ (w724437 a A L m n k + 2) ^ size (A * (v538031 a A L (n - k) + w353121 a 1)) :=
      Nat.one_le_pow _ _ (by omega)
    have hsum : 1 + k * (2 ^ t + 1) + 2 ^ t + 1 = 1 + (k + 1) * (2 ^ t + 1) := by ring
    rw [w724437, ← hsum]
    calc 2 * (w724437 a A L m n k + 2) ^ size (A * (v538031 a A L (n - k) + w353121 a 1)) + 2
        ≤ 4 * (w724437 a A L m n k + 2) ^ size (A * (v538031 a A L (n - k) + w353121 a 1)) := by linarith
      _ ≤ _ := key

end w735583

open w735583 in
theorem w053697 : w735583 := by
  intro w397415 w060308 a A L m n X J hA hL hX hn w513829 i hi
  have w328243 := w060308 a A L n hA hL hn
  have hsize : ∀ k ≤ n, size (A * (v538031 a A L k + w353121 a 1)) ≤ 2 ^ 2 ^ (A * (v538031 a A L n + w353121 a 1)) :=
    fun k hk => by
      unfold size
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (w208898 w397415 hA hL hk) _)))
  have hc : 0 < w353121 a 1 := by unfold w353121; positivity
  have w128125 : a + 2 ≤ w353121 a 3 := by
    have : 1000 * (a + 1) ≤ w353121 a 3 := Nat.le_self_pow (by norm_num) _
    omega
  have w669199 : A ≤ A * (v538031 a A L n + w353121 a 1) := Nat.le_mul_of_pos_right A (by omega)
  have hℓ : n + 2 ≤ 2 ^ (A * (v538031 a A L n + w353121 a 1)) := by
    have := Nat.lt_two_pow_self (n := A * (v538031 a A L n + w353121 a 1))
    omega
  have w354342 : 1 + (n - i + 1) * (2 ^ (A * (v538031 a A L n + w353121 a 1)) + 1) ≤ 2 ^ (A ^ (2 * n + 2) * L) := by
    have h1 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self (n := n + 1)
    have h2 : n - i + 1 ≤ n + 1 := by omega
    calc 1 + (n - i + 1) * (2 ^ (A * (v538031 a A L n + w353121 a 1)) + 1)
        ≤ 1 + (n + 1) * (2 ^ (A * (v538031 a A L n + w353121 a 1)) + 1) := by gcongr
      _ ≤ (n + 2) * 2 ^ (A * (v538031 a A L n + w353121 a 1)) := by nlinarith
      _ ≤ 2 ^ (n + 1) * 2 ^ (A * (v538031 a A L n + w353121 a 1)) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (A * (v538031 a A L n + w353121 a 1) + n + 1) := by ring
      _ ≤ 2 ^ (A ^ (2 * n + 2) * L) := Nat.pow_le_pow_right two_pos w328243
  have w800715 := w489802 a A L m n (n - i)
  refine ⟨by unfold v455516; omega, by unfold v455516; omega, ?_, ?_⟩
  · have hr := w053370 (m := m) hsize (n - i) (by omega)
    have key := w980114 (M := m + 2) (by omega) hr (hsize i hi)
    have hN : 4 * (v455516 a A L m n i + 2) ^ size (A * (v538031 a A L i + w353121 a 1)) ≤
        (m + 2) ^ size (A ^ (2 * n + 2) * L) := by
      refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
      unfold size
      refine Nat.pow_le_pow_right two_pos (le_trans (le_of_eq ?_) w354342)
      ring
    have w463900 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc _ ≤ ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) w463900
      _ ≤ J := w513829
  · intro w660186
    have hk : n - i = n - (i + 1) + 1 := by omega
    have w053627 : n - (n - (i + 1)) = i + 1 := by omega
    unfold v455516
    rw [hk, w724437, w053627]

end w439130.V.w121505.v126221
