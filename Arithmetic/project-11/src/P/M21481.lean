import P.M12257
import P.M55144
import P.M28830
import P.M64457
import P.M82554
import P.M29253
import P.M84643
import P.M06841
import P.M33001
import P.M05043
import P.M39781
import P.M05003
import P.M41457
import P.M70515
import P.M62122
import P.M98537
import P.M17407
import P.M51623

namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w873140 E E.w980052

theorem w781435 : w448327 w854341 :=
  w779547 _ _ _ w457506
    (w480112 (w888756 w561006 w476106))
    (w954314 w659666 w961118 w238460) w775917
        w449849 w476106

theorem w835963 (aux : w722405) (w667821 : w185718) : w095365 :=
  w705753 (w722422 aux w667821 w891132 w116947
      w855810
    w948666 w971573) w451207
        w811882
    w855810

def w679185 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  w604560 (w761581 fun N q d t u => (2 ^ w701091 N q d t u + 1) * (w854341 N q d t u + 1))

theorem w083402 (alg : w095365) : w155753 w679185 := by
  refine w570099 _ (w510543 _
      (w135334 (fun N q d t u hN hd => ?_)
    w657409 w981804 w506782 w781435 alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := w981804 N q d t u hN hd
  have bound := w200403 (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (w291855 N q d) < Fintype.card (w295913 N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : w040448 N q d t u ≤ 5 * w040448 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * w040448 N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ w693281.w713114 k :=
      sq k ▸ w693281.w631426.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine w942365 (w693281.w631426.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (w794403 _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem w723694 {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : w098372 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem w586875 {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : w701091 N q d (2 * t + 1) u ≤ 2 ^ y) : w098372 0 y 14 (w679185 N q d t u) := by
  have s := w003917 (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := w104703 (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @w049637 0 y hy
  have hQ := w723694 le_rfl h
  rw [w701091] at h
  have hC := w723694 (y := y) (s.v818318 w569263).2 (by omega)
  have hu := w723694 (y := y) s.w847157 (by omega)
  have hd := w723694 (y := y) ((Nat.le_succ d).trans s.w119525) (by omega)
  have hN' := w723694 (y := y) s.w880545 (by omega)
  have hr := w723694 (y := y) s.r_le (by omega)
  have ht := (w723694 (y := y) s.w318159 (by omega)).add (c 1)
  exact w098372.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.v558824 (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem w069831 {n R d t : ℕ} (hn : 2 ≤ n) : w543805 w679185 w029046
    (w326984 w426207)
    (w004418 w029046) (fun _ _ d => d) w112560 n R d t ≤ w311950 n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          w098372 0 y 14 (w679185 N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => w586875 h₁ (by omega)
      ((w348999 hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize w679185 = w939421 at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @w049637 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := w723694 (y := y) (two n) (by omega)
  have hR := w723694 (y := y) (two R) (by omega)
  have ht := w723694 (y := y) (two t) (by omega)
  have hd := w723694 (y := y) (two d) (by omega)
  have hq := w723694 (y := y) (pow R) (by omega)
  have h₂ := w723694 (y := y) (pow 2) (by omega)
  have h₄ := w723694 (y := y) (pow 4) (by omega)
  have hF := w723694 (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).v558824 (Nat.sub_le _ 1)
  have hX := (hn'.mul (show w098372 0 y 14 _ from le_rfl)).v558824 sum
  have hM : w098372 0 y 12 (w029046 n R d) := w098372.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := w098372.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (w098372.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem w230480 (aux : w722405) (w667821 : w185718) : w937552 :=
  fun n R d t hn K _ _ hd L T w254510 w461042 hF x hx h₁ h₂ =>
    w090685 (w083402 (w835963 aux w667821)) w173045
        w428890
    w756813 w100439 w978477 w223864 w502564 w872048 w316363 w199536
    w070808 w919296 w182257
        w402018 w164605
    n R d t hn K hd L T w254510 w461042 hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w069831 hn))
      (zero_le_one.trans (w164605.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end w403962.w560503.w338905
