import P.M90400
set_option autoImplicit false

namespace w258468.w460094.W
open w258468.W

theorem w411932 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (w618418 : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ w199358 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : w488775 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : w488775 7 (100 ^ 8) (n + M n) (M n) := w488775.v570375 (Nat.le_add_left _ _)
  have h3 : w488775 7 (100 ^ 8 + 1) (n + M n) n := w488775.v570375 (Nat.le_add_right _ _)
  have h4 : w488775 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) := w488775.v639272 (w488775.add h3 (w488775.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [w618418]; ring
    _ ≤ w199358 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ w199358 7 (100 ^ 8 + 3) (n + M n) := w235323 le_rfl (by norm_num) le_rfl

theorem w492640 : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (w641148 (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (w641148 (k := 7) (by norm_num)).1

theorem v308409 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (w618418 : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, w199358 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := w411932 fb w618418 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc w199358 7 8 (0 + 1 + M (0 + 1)) ≤ w199358 7 8 (w199358 7 (100 ^ 8 + 3) (0 + 1)) := w235323 le_rfl le_rfl s
      _ = w199358 7 (8 + (100 ^ 8 + 3)) (0 + 1) := w237640
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := w895310
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [w492640])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := w411932 fb w618418 (n + 1)
    have t : w488775 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := w488775.pow (w488775.v952775 (j := 0)) (w488775.v952775 (j := 0))
    have u : w488775 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      w488775.add (w488775.add t (w488775.v570375 le_rfl)) (w488775.v952775 (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ w199358 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ w199358 7 8 (n + 1 + M (n + 1)) := w488775.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc w199358 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ w199358 7 8 (w199358 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) := w235323 le_rfl le_rfl s
      _ = w199358 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := w237640
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := w895310
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem w236842 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (w618418 : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : w488775 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := w488775.mono (w488775.v639272 (j := 0) (w488775.v570375 (Nat.le_add_right _ _))) (by norm_num)
  have b : w488775 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := w488775.v639272 (j := 0) (w488775.v570375 (Nat.le_add_left _ _))
  have h : w488775 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) := w488775.mul a (w488775.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ w199358 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ w199358 7 8 (n + 1 + M (n + 1)) := w235323 le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := v308409 fb M0 w618418 n
end w258468.w460094.W
