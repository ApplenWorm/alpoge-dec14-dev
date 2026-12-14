import P.M18451
import P.M68908
import P.M40798

namespace w439130.v274497
open E E.w980052 w906888 w906888.v033979 w906888.w487073 V.v817492
open v599322 (w650241)
open v298554 (w180281)

theorem w395090 {j x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (ha : a ≤ 2 ^ x)
    (hk : w098372 0 (j + 2 * x + 100) 0 k) : w098372 0 (j + 36 * x + 460) 0 (w589510 n a k) := by
  have c := @w049637 0 (j + 2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold w589510 w096240 v298554.w935577 w009727 w223586 w700570
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : w098372 0 (j + 2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : w098372 0 (j + 9 * x + 145) 0 (w564828.w783123 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    w650241 (w180281
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize w564828.w783123 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @w049637 0 (j + 9 * x + 145) (by omega)
  have h2 : w098372 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := v599322.w878061 (y := j + 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (w650241 (w180281 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).w340776
  have m := ((w650241 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((w650241 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := w650241 (w180281 Q (w740079 h₀ hn)) (show _ ≤ j + 36 * x + 420 by omega)
  have u := @w049637 0 (j + 36 * x + 420) (by omega) 1
  have A := w650241 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ j + 36 * x + 420 by omega)
  have A' := w650241 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ j + 36 * x + 420 by omega)
  exact w650241 ((A'.mul (((A.mul (((M.add u).mul (w650241 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem w718078 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (y : ℕ) : (y + 2) ^ 10000 ≤ G' y := by
  have one : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => le_trans ((Nat.pow_le_pow_left (by omega) 100).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2))) (h.1.2 b)
  have up : ∀ b, b ≤ G b := fun b => ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)).trans (one b)
  calc (y + 2) ^ 10000 = ((y + 2) ^ 100) ^ 100 := (pow_mul _ 100 100)
    _ ≤ (G y + 2) ^ 100 := Nat.pow_le_pow_left ((one y).trans (Nat.le_add_right _ 2)) 100
    _ ≤ G^[7] (G (G y)) := (one _).trans (Function.id_le_iterate_of_id_le up 7 _)
    _ ≤ G' y := h.2 y

theorem w978405 {n y : ℕ} (h₀ : 0 < n) (hn : n ≤ y) (k : ℕ) :
    w589510 n y k ≤ (k + 2) ^ (y + 2) ^ 10000 ∧ w397788 n ≤ (y + 2) ^ 10000 := by
  obtain ⟨x, hx, hx'⟩ : ∃ x, 2 ^ x ≤ y ∧ y < 2 ^ (x + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two y⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i, 2 ^ i ≤ k + 2 ∧ k + 2 < 2 ^ (i + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two _⟩
  have i0 : i ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨j, hj, hj'⟩ : ∃ j, 2 ^ j ≤ i ∧ i < 2 ^ (j + 1) :=
    ⟨_, Nat.pow_log_le_self 2 i0, Nat.lt_pow_succ_log_self one_lt_two _⟩
  have hy : y ≤ 2 ^ (x + 20) := hx'.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have w641148 : 2 ^ (x * 36 + 1180) ≤ (y + 2) ^ 10000 :=
    calc 2 ^ (x * 36 + 1180) = (2 ^ x) ^ 36 * 2 ^ 1180 := by rw [pow_add, pow_mul]
      _ ≤ (y + 2) ^ 36 * (y + 2) ^ 1180 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = (y + 2) ^ (36 + 1180) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk : w098372 0 (j + 1) 0 k := ((Nat.le_add_right k 2).trans hi'.le).trans (Nat.pow_le_pow_right two_pos hj')
  refine ⟨?_, ((w740079 h₀ (hn.trans hy)).trans (Nat.pow_le_pow_right two_pos (by omega))).trans w641148⟩
  calc w589510 n y k ≤ 2 ^ 2 ^ (j + (x * 36 + 1180)) :=
        w650241 (y' := j + (x * 36 + 1180))
          (w395090 (j := j) (by omega) h₀ (hn.trans hy) hy (w650241 hk (by omega))) (by omega)
    _ = (2 ^ 2 ^ j) ^ 2 ^ (x * 36 + 1180) := by rw [pow_add, pow_mul]
    _ ≤ (k + 2) ^ 2 ^ (x * 36 + 1180) := Nat.pow_le_pow_left ((Nat.pow_le_pow_right two_pos hj).trans hi) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) w641148

theorem w000807 : w070302 := by
  intro w166170 a G G' step F _ _ ι κ _ _ n s y k J hy hk hn w513829
  obtain ⟨factor, exponent⟩ := w978405 hn (show n ≤ y by omega) k
  have le := w718078 step y
  replace factor := factor.trans (Nat.pow_le_pow_right (by omega) le)
  refine w451509.w563477.w062378 (w166170 n y hn (by omega) F ι κ s k J (by omega) (by omega) (by omega) hk ?_) factor
  refine (((w539082 _ F).2.1 _ _ factor).trans ((w539082 _ F).2.2.2.1 _ _ (exponent.trans le))).trans ?_
  simpa [v033979.v538031, w067547] using w513829

end w439130.v274497
