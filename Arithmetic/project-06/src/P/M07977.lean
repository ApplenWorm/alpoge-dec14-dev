module

public import P.M32845

@[expose] public section

namespace w357961.v810778.w714973
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
noncomputable section

lemma w742563 (w : ℕ) : 0 < w553964 w := pow_pos (Nat.succ_pos _) 3

lemma w168669 {w w' : ℕ} (e : w ≤ w') : w553964 w ≤ w553964 w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma w533282 (w : ℕ) : w553964 (2 * w) ≤ 8 * w553964 w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc w553964 (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * w553964 w := by rw [mul_pow, w553964]; norm_num

lemma w381760 {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {w196953 : Frame} {T h i : ℕ} {p q : w926654} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma w746408 (H : v505362 w196953 T h i p W N τ u) (e : p.Le q) (hF : w196953.Flat i (i + q.f670928) h) : v505362 w196953 T h i q W N τ u :=
  fun Q J w613442 Kv _ _ _ _ a b c d => (H Q J w613442 Kv a b c d).mono e hF

lemma w115250 (H : w839467 w196953 T h i p N τ u) (e : p.Le q) (hF : w196953.Flat i (i + q.f670928) h) : w839467 w196953 T h i q N τ u :=
  fun J w613442 Kv _ _ _ b c d => (H J w613442 Kv b c d).mono e hF

lemma w013334 (H : v505362 w196953 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    v505362 w196953 T h i p W' N' τ' u' :=
  fun Q J w613442 Kv _ _ _ _ a' b' c' d' => H Q J w613442 Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma w633992 (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    v505362 w196953 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J w613442 Kv _ _ _ _ hQ w513829 hτ hu
  refine Box.v376620 ?_ fun x => w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _
  let := Val.v509967
  have one : w516496 (1002 * (N * b * (k + 1) ^ 2)) (w682678 (J := J) (w613442 := w613442) (Kv := Kv)) := w043679 w513829 hN (by omega)
  exact w379299.v807956 (w550935 (w613196 fun q : Q => w609473 one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma w522472 (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : v505362 w196953 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    v505362 w196953 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J w613442 Kv _ _ _ _ hQ w513829 hτ w573381
  have h5 : (card w613442 + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card w613442 + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have w544475 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((w860697 T η Q J w613442 Kv (w513829.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ w573381)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card w613442 + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ w544475
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card w613442 + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ w544475
  · simpa [v188849] using hQ
  · simp [v188849]
  · simp

lemma w159756 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : v505362 w196953 T h i p 3 (16 * N') T u) :
    w839467 w196953 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J w613442 Kv _ _ _ w513829 hτ w573381
  have w857491 : ∀ e ≤ 12, (card w613442 + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have w353121 : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((w287353 T N' J w613442 Kv hT (w513829.trans hN) h1 ?_).mono (w353121 _ (w857491 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) w573381)
  · exact (Nat.mul_le_mul_left _ (w857491 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact w353121 _ (by simpa using w857491 1 (by norm_num))

end
end w357961.v810778.w714973
