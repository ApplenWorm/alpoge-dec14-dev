import P.M33156

namespace w439130.v819083.w161328
open w439130.V w439130.V.v817492
open w351061 (w719260)

private theorem w717281 (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem w857518 (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      w719260 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        w717281 _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (w717281 _ _)
    _ = w719260 2 (2918 * (g + 12)) := by simp [w719260, mul_comm]

private theorem w834081 (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : w719260 h x ≤ w719260 h y := by
  induction h with
  | zero => simpa [w719260] using hxy
  | succ h ih => simpa [w719260] using Nat.pow_le_pow_right (by norm_num) ih

private theorem w944682 {c Y : ℕ} (hc : c ≤ w719260 2 Y) :
    c * w719260 3 Y ≤ w719260 3 (Y + 1) := by
  have h3 : w719260 3 Y = 2 ^ w719260 2 Y := by simp [w719260]
  have w977972 : w719260 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [w719260]
  have h2 : w719260 2 Y = 2 ^ 2 ^ Y := by simp [w719260]
  rw [h3, w977972]
  calc c * 2 ^ w719260 2 Y ≤ 2 ^ c * 2 ^ w719260 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + w719260 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem w198332 (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have w264636 : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [w719260]
  omega

private theorem w333302 {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ w719260 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ w719260 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ w719260 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := w198332 g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ w719260 3 Y := by
    have : w719260 3 Y = 2 ^ w719260 2 Y := by simp [w719260]
    have := Nat.lt_two_pow_self (n := w719260 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * w719260 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((w944682 hc).trans (w834081 3 hY))

private theorem w582297 (w204204 : w575420) (g : ℕ) : g ≤ (w522146 (g + 1))^[9 ^ (2 + 1)] g ∧
    (w522146 (g + 1))^[9 ^ (2 + 1)] g ≤ w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (w522146 (g + 1))^[9 ^ (2 + 1)] ((w522146 (g + 1))^[9 ^ (2 + 1)] g) ≤
        w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨w350180, hclosed, w947525⟩ := w204204 (g + 1)
  obtain ⟨w453135, -⟩ := w947525 (w522146 (g + 1)) w350180
  obtain ⟨-, hWY, -, -⟩ := w198332 g
  have w962639 : (w522146 (g + 1))^[9 ^ (2 + 1)] ((w522146 (g + 1))^[9 ^ (2 + 1)] g) ≤
      w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((w857518 g).trans (w834081 2 hWY))
  have w044020 := w453135 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := w453135 0 (9 ^ (2 + 1)) ((w522146 (g + 1))^[9 ^ (2 + 1)] g)
    ((w522146 (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at w044020 hS2
  exact ⟨w044020, hS2.trans w962639, w962639⟩

private theorem w773266 (g : ℕ) :
    w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ w719260 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      w719260 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        w719260 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      w719260 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ w719260 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := w198332 g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : w719260 3 Y = 2 ^ w719260 2 Y := by simp [w719260]
  have w194575 : w719260 2 Y < w719260 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have w758866 : w719260 3 Y + 1 ≤ w719260 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := w333302 (g := g) (m := 0) (R := w719260 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ w719260 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (w834081 3 hXY) 1, w758866⟩
theorem w140324 (w204204 : w575420) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (w522146 (g + 1))^[9 ^ (2 + 1)] g ∧
      (w522146 (g + 1))^[9 ^ (2 + 1)] ((w522146 (g + 1))^[9 ^ (2 + 1)] g) ≤ w719260 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      w719260 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ w719260 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (w522146 (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (w719260 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          w719260 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨w044020, w246507, w962639⟩ := w582297 w204204 g
  obtain ⟨w791868, w745764, w369358⟩ := w773266 g
  refine ⟨w044020, w962639.trans (by omega), w745764.trans w369358, fun R hR => w333302 hm ?_ w745764⟩
  have h3 : w719260 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ w719260 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [w719260]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) w246507)

end w439130.v819083.w161328
