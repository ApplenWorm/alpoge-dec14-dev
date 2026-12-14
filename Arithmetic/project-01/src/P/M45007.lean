import P.M33156

noncomputable section
namespace w439130.v819083.w487288
open w439130.w906888 w439130.w906888.w487073
open w351061 (w719260)

private theorem w584259 (h x : ℕ) : w719260 (h + 1) x = 2 ^ w719260 h x := rfl

private theorem w834081 : ∀ h : ℕ, Monotone (w719260 h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [w584259, w584259]
    exact Nat.pow_le_pow_right (by norm_num) (w834081 h hab)

private theorem w742445 : ∀ h x : ℕ, x ≤ w719260 h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [w584259]
    exact (w742445 h x).trans (Nat.lt_two_pow_self).le

private theorem w851474 {x : ℕ} (hx : 1 ≤ x) : 4 * (w719260 3 x + 1) ≤ w719260 3 (x + 1) := by
  have h3 : w719260 3 (x + 1) = 2 ^ (w719260 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : w719260 3 x = 2 ^ w719260 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ w719260 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : w719260 2 x + 3 ≤ w719260 2 x ^ 2 := by nlinarith
  have w462571 : 2 ^ (w719260 2 x + 3) ≤ 2 ^ w719260 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ w719260 2 x := Nat.one_le_two_pow
  rw [pow_add] at w462571
  rw [h3, h2]
  norm_num at w462571
  linarith

private theorem w841492 {u v : ℕ} (h : u ≤ 5 * v) (w573381 : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ w573381
  nlinarith

private theorem w395124 {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem w316808 (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have w573381 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := w841492 ha w573381
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact w395124 hc (Nat.one_le_pow _ _ (by omega))

private theorem w838882 (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem w241617 (g : ℕ) :
    4 * (w719260 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ w719260 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (w851474 hx).trans (w834081 3 (w316808 g))

private theorem w342611 (hS : w155274) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ v088870 B F) ∧ (∀ B B' : ℕ, B ≤ B' → v088870 B F ≤ v088870 B' F) ∧
      ∀ B : ℕ, 4 * v088870 B F ≤ v088870 (4 * B) F := by
  obtain ⟨-, hL⟩ := hS F
  refine ⟨fun B => ?_, fun B B' hB => ?_, fun B => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hL B
    rw [h2]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  · obtain ⟨h1, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL B'
    rw [h2, h2']
    exact mul_le_mul (by exact_mod_cast hB) (h3 B' hB) (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨-, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL (4 * B)
    rw [h2, h2']
    push_cast
    have := mul_le_mul_of_nonneg_left (h3 (4 * B) (by omega)) (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith

private theorem w396072 (hS : w155274) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * v088870 c F ≤ v088870 C F := by
  obtain ⟨w547274, hmono, hmul⟩ := w342611 hS F
  have w463900 : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := w547274 c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem w021873 (hS : w155274) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * v088870 (w719260 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      v088870 (w719260 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  w396072 hS (Nat.add_le_add_right (hn.trans ((w838882 g).trans (w742445 3 _))) 1)
    (w241617 g) F

end w439130.v819083.w487288
