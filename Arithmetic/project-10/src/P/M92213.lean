module

public import P.M07977

@[expose] public section

namespace w357961.v810778.w714973
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
noncomputable section

variable {V : Val} {w196953 : Frame} {T h i N N' τ u v : ℕ}

lemma w023256 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (h2 : 16 * N' ≤ 2 ^ T) (hu : (τ + T) ^ 12 ≤ u)
    (w573381 : N' * u ≤ v) (hv' : v ≤ 2 ^ T) : ∃ W k, k ≤ T / 4 + 4 ∧ W * 2 ^ k ≤ 24576 * N' ∧ ∀ p : w926654,
      w196953.Flat i (i + p.f670928) h → v505362 w196953 T h i p W (2 ^ k) k u →
      w839467 w196953 T h i (p + ⟨0, 10 ^ 19 * v, 10 ^ 19 * v, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  have w314287 : 0 < N' := (pow_pos two_pos _).trans_le h1
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (16 * N') := ⟨_, rfl⟩
  have m1 : 16 * N' ≤ 2 ^ m := hm ▸ Nat.le_pow_clog one_lt_two _
  have w066881 : m ≤ T := hm ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 h2
  have w894543 : 2 ^ m ≤ 32 * N' := hm ▸ (w381760 (by omega)).trans (by omega)
  obtain ⟨η, hη⟩ : ∃ η, η = (m + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (η + 3) / 2 := ⟨_, rfl⟩
  have e1 : 2 ^ (2 * η) ≤ 64 * N' :=
    calc 2 ^ (2 * η) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ 64 * N' := by rw [pow_succ]; omega
  have e2 : 3 * (2 * 2 ^ η) * 2 ^ (2 * θ) ≤ 3072 * N' :=
    calc 3 * (2 * 2 ^ η) * 2 ^ (2 * θ) ≤ 3 * (2 * 2 ^ η) * 2 ^ (η + 3) := by gcongr; omega
      _ = 48 * 2 ^ (2 * η) := by ring
      _ ≤ 3072 * N' := by omega
  have tag : ∀ a ≤ T * T, a ^ 5 ≤ u := fun a ha =>
    calc a ^ 5 ≤ (T * T) ^ 5 := Nat.pow_le_pow_left ha 5
      _ = T ^ 10 := by ring
      _ ≤ (τ + T) ^ 10 := Nat.pow_le_pow_left (by omega) 10
      _ ≤ (τ + T) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ u := hu
  have w355979 : 3 * T ≤ T * T := Nat.mul_le_mul_right _ (by omega)
  refine ⟨3 * (2 * 2 ^ η) * (2 * 2 ^ θ), θ + 2, by omega, ?_, fun p hF H => ?_⟩
  · calc 3 * (2 * 2 ^ η) * (2 * 2 ^ θ) * 2 ^ (θ + 2) = 8 * (3 * (2 * 2 ^ η) * 2 ^ (2 * θ)) := by ring
      _ ≤ 24576 * N' := by omega
  have second := w522472 (η := θ) (N := 3 * 2 ^ η) (τ := η) (m := 3072 * v)
    (calc 3 * 2 ^ η ≤ 2 ^ (η + 2) := by rw [pow_add]; omega
      _ ≤ 2 ^ (2 * θ) := Nat.pow_le_pow_right two_pos (by omega))
    (tag _ (by omega)) ((Nat.mul_le_mul_right u e2).trans (by rw [mul_assoc]; omega))
    (w013334 H le_rfl (by rw [pow_add]; omega) (by omega) le_rfl)
  have first := w522472 (η := η) (N := 16 * N') (τ := T) (m := 192 * v)
    (m1.trans (Nat.pow_le_pow_right two_pos (by omega))) (tag _ (by omega))
    (calc 3 * 2 ^ (2 * η) * u ≤ 3 * (64 * N') * u := by gcongr
      _ = 192 * (N' * u) := by ring
      _ ≤ 192 * v := by omega) second
  refine w115250 (w159756 hT hN h1 hu w573381 hv' first) ⟨le_rfl, ?_, ?_, le_rfl, le_rfl⟩ hF
  · show p.cm + 40 * (3072 * v) + 40 * (192 * v) + 200 * v ≤ p.cm + 10 ^ 19 * v
    omega
  · show p.s + (2 * 10 ^ 15 * (3072 * v) + 40 * (3072 * v)) + (2 * 10 ^ 15 * (192 * v) + 40 * (192 * v)) +
      (200 * v + 200 * v) ≤ p.s + 10 ^ 19 * v
    omega

lemma w623614 {x C n L : ℕ} (hx : 0 < x) (hT : 2 ≤ T) (n0 : 0 < n) (hn : n ≤ T) (hL : L ≤ Nat.log 2 T + 1)
    (hu : T ^ (2 * x + C + 10) ≤ u) : ∃ w, n ∣ w ∧ u ≤ x ^ L * w ∧ x ^ L * w ≤ 2 * u ∧ C * (2 * T) ^ 5 ≤ w := by
  have w229205 : 0 < x ^ L := pow_pos hx L
  have w462571 : x ^ L ≤ T ^ (2 * x) :=
    calc x ^ L ≤ (2 ^ x) ^ (Nat.log 2 T + 1) :=
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le L).trans (Nat.pow_le_pow_right (by positivity) hL)
      _ = (2 ^ Nat.log 2 T * 2) ^ x := by rw [← pow_succ, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T * T) ^ x := Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) hT) x
      _ = T ^ (2 * x) := by rw [pow_mul, sq]
  have w654594 : ∀ r ≤ T ^ (C + 10), x ^ L * r ≤ u := fun r hr =>
    (Nat.mul_le_mul w462571 hr).trans (by rwa [← pow_add, ← add_assoc])
  have d0 : 0 < x ^ L * n := Nat.mul_pos w229205 n0
  have hd : x ^ L * n ≤ u := w654594 n (hn.trans (Nat.le_self_pow (by omega) T))
  have e : x ^ L * ((u / (x ^ L * n) + 1) * n) = u / (x ^ L * n) * (x ^ L * n) + x ^ L * n := by ring
  have lo := Nat.lt_div_mul_add (a := u) d0
  have up := Nat.div_mul_le_self u (x ^ L * n)
  refine ⟨(u / (x ^ L * n) + 1) * n, Dvd.intro_left _ rfl, by omega, by omega, ?_⟩
  refine Nat.le_of_mul_le_mul_left ((w654594 _ ?_).trans (by omega)) w229205
  calc C * (2 * T) ^ 5 ≤ T ^ C * (T * T) ^ 5 :=
        Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hT) 5)
    _ = T ^ (C + 10) := by ring

end
end w357961.v810778.w714973
