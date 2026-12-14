import P.M29243
import P.M86761
import P.M45407
import P.M26213

namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w873140 E.w980052

section w177257
variable {x y a b : ℕ}
private theorem v908994 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem v315885 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem w968797 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem v637389 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := w968797 h' hab
  rw [pow_succ]
  omega
private theorem v330263 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  v637389 h (b := 0) le_rfl (Nat.zero_le a)
private theorem v660036 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  v637389 (w968797 h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end w177257

private theorem w660243 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def w564015 (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (w852908 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def w755290 (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def v022429 (N q d t u : ℕ) : ℕ := 1024 * (w564015 N q d t u * (d + 1)) * w755290 N q

def w701091 (N q d t u : ℕ) : ℕ := 2 ^ 86 * (v022429 N q d t u ^ 7 * (w401937 N q t + 1) ^ 3)

structure v721114 (N q d t u z : ℕ) : Prop where
  w865349 : 64 ≤ z
  w345956 : N ≤ w401937 N q t + 1
  w880545 : N ≤ 2 ^ z
  w213170 : q ≤ 2 ^ z
  w119525 : d + 1 ≤ 2 ^ z
  w318159 : t ≤ 2 ^ z
  w847157 : u ≤ 2 ^ z
  l_le : w852908 N q t ≤ 2 ^ z
  w042251 : w786239 N q ≤ 2 ^ z
  r_le : w362988 N q t ≤ 2 ^ (2 * z)
  order : w401937 N q t + 1 ≤ 2 ^ (2 * z)
  types : w016952 N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem w390396 (hN : 1 ≤ N) : w401937 N q t + 1 = w982458 N t ^ 2 * (2 * w051587 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold w982458; positivity) (by unfold w051587; omega))

theorem w003917 (hN : 1 ≤ N) : v721114 N q d t u (w564015 N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : w051587 N q + 4 ≤ w786239 N q := by unfold w786239; omega
  have hX : w982458 N t ≤ w852908 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ w982458 N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ w982458 N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * w786239 N q ≤ w852908 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (w852908 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (w390396 (q := q) (t := t) hN).trans_le
    (v908994 (v315885 (hX.trans hl) 2) ((show 2 * w051587 N q ≤ _ by omega).trans hl))
  have hr : w362988 N q t ≤ w982458 N t * (w401937 N q t + 1) := by
    rw [w362988, w982458, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ w852908 N q t by omega).trans hl
  unfold w564015
  refine ⟨by omega, ?_, w968797 hN' (by omega), w968797 hq (by omega), w968797 (log _) (by omega),
    w968797 ((show t ≤ _ by omega).trans hl) (by omega),
        w968797 (Nat.le_of_succ_le (log (u + 1))) (by omega),
    w968797 hl (by omega), w968797 ((show w786239 N q ≤ _ by omega).trans hl) (by omega),
    w968797 (hr.trans (v908994 (hX.trans hl) hm)) (by omega), w968797 hm (by omega),
        w968797 (v908994 hq hN') (by omega)⟩
  rw [w390396 hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold w051587; omega))

theorem w167705 {V : ℕ} (hV : w844545 N q d t + 2 + w609865 N q d t u ≤ V) :
    ∀ j, w048044 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [w048044]
  | 1 => by
    have := Nat.mul_le_mul_left d (show w844545 N q d t ≤ V by omega)
    rw [w048044]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (w167705 hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (w048044 N q d t u (j + 1) + w844545 N q d t) + 2 +
        w609865 N q d t u ≤
      4 * (w048044 N q d t u (j + 1) + V) by omega)
    rw [w048044, pow_succ', mul_assoc]
    nlinarith

theorem v721114.v818318 (h : v721114 N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    w040448 N q d t u ≤ 2 ^ (2 ^ 9 * (P * (w401937 N q t + 1))) ∧ w854341 N q d t u ≤
        2 ^ (P * (w401937 N q t + 1)) := by
  obtain ⟨hz, w194011, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : w493496 N q d t ≤ 2 ^ (6 * z) := w968797
    (v660036 (v908994 (v908994 (v908994 (w660243 2) hd) (v315885 hN 2)) (v660036 hl hs)) (w660243 1))
        (by omega)
  have hT : w757562 N q d t ≤ 2 ^ (13 * z) := w968797
    (v660036 (v660036 (v908994 (v908994 (v660036 (v908994 (w660243 4) hm) (w660243 4))
        (v660036 hm (w660243 1))) (v660036 hr
    (w660243 1))) (v908994 (w660243 8) ha)) (w660243 5)) (by omega)
  have he : w121947 N q d t ≤ 2 ^ (7 * z) := w968797
    (v908994 hd (v660036 (v908994 (v908994 (v660036 hm (w660243 1)) hN) (v660036 hl hs)) (w660243 1)))
        (by omega)
  have hg : w492922 N q t ≤ 2 ^ (4 * z) := w968797
    (v908994 (v908994 hl hN) hr) (by omega)
  generalize hn : w401937 N q t + 1 = n at w194011 ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := w968797 ((Nat.factorial_le_pow N).trans (v315885 hN N))
        (Nat.mul_le_mul_left z w194011)
    exact w968797
      (v908994 (v660036 (v660036 (v660036 (v660036 hg hr) (v908994 he hd)) hd) (w660243 4))
          (v660036 (v660036 (v660036
      (v908994 (v908994 (v908994 (w660243 8) (v660036 hN (w660243 1))) (v660036 he (w660243 1)))
          (v660036 (v660036 (v660036
      (v660036 (v660036 (v908994 (w660243 16) (v315885 (v660036 hd (w660243 1)) 2))
          (v908994 (v660036 hd (w660243 1))
      (v315885 hN 2))) (v908994 (v660036 hd (w660243 1)) hN)) (v908994 (w660243 2) hN)) hd)
          (w660243 3))) (v660036
      (v660036 (v908994 (v908994 (w660243 16) (v315885 (v660036 hd (w660243 1)) 2))
          (v660036 (v660036 (v660036 (v660036
      (v660036 (v660036 (w660243 2) (v908994 hy hd)) (v908994 (v908994 (v660036 hd (w660243 2)) hg) hy))
          (v908994 (v908994
      hg hy) hd)) hy) (v908994 (v908994 hr hy) hd)) (v908994 hr hd))) hN) (w660243 1)))
          (v660036 (v908994 (w660243 2) hw)
      (v908994 (v908994 (v908994 (w660243 64) (v315885 (v660036 hd (w660243 1)) 3))
          (v660036 hu (w660243 1))) hN)))
      (w660243 1))) (by omega)
  have hD : w658495 N q d t ≤ 2 ^ (17 * z) := w968797
    (v908994 (v908994 hN (v660036 hl hs)) hT) (by omega)
  have hw : (w658495 N q d t + 2 * w401937 N q t + 4) ^ (4 * w401937 N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    w968797 (v315885 (w968797 (b := 20 * z) (v660036 (v660036 hD (v908994 (w660243 2) hm)) (w660243 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : w844545 N q d t ≤ 2 ^ (100 * (z * n)) := w968797
    (v660036 hw (v908994 (v660036 hm (w660243 1)) hD)) (by omega)
  have hc : w609865 N q d t u ≤ 2 ^ (150 * (z * n)) := w968797
    (v908994 (v908994 (v908994 hd hN) (v660036 hu (w660243 1)))
        (v660036 (v660036 (v908994 (v908994 (w660243 2) hT) (v660036
    (v908994 (v908994 (w660243 2) ha) he) (v908994 (w660243 2) ha))) hT)
        (v908994 (v908994 (w660243 2) hκ) hN))) (by
    omega)
  have hE : w048044 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact w968797 (((Nat.le_add_right _ _).trans (w167705 le_rfl (d + 1))).trans (v908994 (v315885
      (v908994 (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (v660036 (v660036 hκ (w660243 2)) hc))) (by omega)
  have w745764 := (w761676 N q d t u (Nat.le_succ d)).trans hE
  have hG : w041529 N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := w968797
    (v660036 (v660036 (v908994 (w660243 4) (v660036 w745764 hκ)) (w660243 2)) hc) (by omega)
  replace hw : w993189 N q d t ≤ 2 ^ (30 * z) := w968797
    (v660036 (v660036 (v660036 (v660036 (v908994 (v908994 (w660243 4) ha) he) (v908994 (w660243 4) ha))
        (v908994 (v908994 hg
    hy) (v660036 (v908994 (v908994 (w660243 8) hd) hN) (w660243 8)))) (v908994 (w660243 4) hN))
        (w660243 4)) (by omega)
  exact w968797
    (v315885 (v660036 (v660036 (v660036 (v660036 (v660036
        (v660036 (v660036 (v660036 (v660036 (v660036 (v660036 (v660036 (v660036
    (v660036 (v660036 (v660036 (v660036 (v660036 hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (w660243 10)) 8) (by omega)

theorem w569263 : 1024 * (w564015 N q d t u * (d + 1)) ≤ v022429 N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem v728609 (hN : 1 ≤ N) : Fintype.card (w295913 N q d) * d ≤ 2 ^ 15 * v022429 N q d t u ^ 3 := by
  have e : Fintype.card (w295913 N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ w755290 N q ^ 3 :=
    (w968797 (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * w755290 N q ≤ v022429 N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold w564015; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * w755290 N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * w755290 N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem w104703 (hN : 1 ≤ N) : w564015 N q d t u * 1024 ≤ v022429 N q d t u * (w401937 N q t + 1) ∧
    v022429 N q d t u * (w401937 N q t + 1) ≤ v022429 N q d t u ^ 7 * (w401937 N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      w569263).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem w200403 (hN : 1 ≤ N) : (w761092 w257939 (Fintype.card (w295913 N q d) * d) (d + 1)
    (w401937 N q t + 1)
    (w693281.w713114 (5 * w040448 N q d t u ^ 2)) +
        1) * w693281.w713114 (5 * w040448 N q d t u ^ 2) ≤
            2 ^ w701091 N q d t u := by
  have h := w003917 (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.w865349
  have hP := w569263 (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : w564015 N q d t u ≤ w564015 N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ w564015 N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := w104703 (q := q) (d := d) (t := t) (u := u) hN
  have hk := w968797 (b := 2 ^ 17 * (v022429 N q d t u * (w401937 N q t + 1)))
    (w827161 (by omega) (v908994 (show 5 ≤ 2 ^ 3 by norm_num) (v315885 (h.v818318 hP).1 2))) (by omega)
  have hB := w915111 (s := d + 1) (by omega) (by omega) (v728609 hN) (Nat.succ_pos _)
    (w968797 (v908994 (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine w968797 (v908994 (v330263 hB) hk) ?_
  rw [w701091, mul_assoc (_ ^ 7), ← pow_succ]
  generalize v022429 N q d t u ^ 7 * (w401937 N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem w348999 {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    w701091 N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := v315885 (w660243 R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : w051587 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (v908994 (v908994 (show 8 ≤ 2 ^ 3 by norm_num) (v330263 hR)) hN)
    unfold w051587
    omega
  have hρ := w660243 (n + R + 1)
  have hb' := hb.trans (v315885 hρ 2)
  have ht' := ht.trans (v908994 (v908994 (w660243 4) hρ) (v908994 (v315885 (w660243 n) 2) ht₀))
  have hl := log (x := w852908 N (R ^ n) t') (v908994
      (v908994 (v908994 (show 16 ≤ 2 ^ 4 by norm_num) hN) (v660036 (v660036 hb'
    (v908994 (w660243 2) (v660036 (v660036 hN (v908994 (v330263 hb') hN)) hb'))) (w660243 4))) ht')
  have hu' := log (v330263 (hu.trans (v908994 (v908994
      (v908994 (v908994 (w660243 2) hR) (v315885 (w660243 n) 2)) hρ) ht₀)))
  have hY : w755290 N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := w968797 (v315885 le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (v330263 hR)
  have hd' := log hd
  have w354928 : n ≤ n + R + 1 := by omega
  rw [w701091, v022429, w564015, w390396 h₁, w982458]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : w755290 N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (w755290 _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end w403962.w560503.w338905
