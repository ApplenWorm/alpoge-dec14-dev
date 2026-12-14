import P.M79380
import P.M86231
import P.M48687
import P.M52458

namespace w439130.v447140.v804606
open w439130.E

def w265749 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := w761581 (w135238 (w893043 v823908.v088870 w949398) w854341)

theorem w430999 : w065262 w265749 :=
  w642624 v823908.w488247 w054233 w530777 w657409 w157350
    w506782 w769608 w915674 w284263

theorem w582772 :
    w634511
      (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046) w112560) :=
  w426400 w430999 w890890 w239715 w756813 w632890
    w545633 w223864 w502564 w872048 w316363 w899728
    w402018 w017003

theorem w116961 :
    w955737 (w710467 (w645805 (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046)
      w112560)) w331184) :=
  w952266 w582772

theorem w826875 {n e d A A' : ℕ} (h : w339044 n e d A) (hA : A ≤ A') : w339044 n e d A' := by
  intro K _ _ hK α P hα hP k hk w713276
  refine (h K hK α P hα hP k hk w713276).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := w355536 α
  have h₂ : 0 ≤ ∑ i, w819823 (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => w355536 _
  have h₃ := w441119 (K := K)
  simp only [w561748]
  linarith

def w425891 (n e d : ℕ) : ℕ := 2 ^ 2 ^ w351061.w719260 4 (n + e + d + 440)

namespace w363232
open w980052

variable {y n N q d t s u : ℕ}

theorem w265523 (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem w790401 {h a : ℕ} (ha : a ≤ 2 ^ y) : w098372 h y 0 a := w397003 ha

theorem w719995 {h a : ℕ} (ha : a ≤ y) : w098372 h y 0 a :=
  w790401 (ha.trans Nat.lt_two_pow_self.le)

theorem w354050 {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : w098372 h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ w351061.w719260 h y :=
        Nat.pow_le_pow_right two_pos ((w265523 hy).trans (Nat.pow_le_pow_right two_pos (w742445 h y)))

theorem w142693 (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem w261672 (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (w142693 m))

theorem w223158 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) : w098372 0 y 10 (w051587 N q) := by
  have c := @w049637 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.v558824 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem w190432 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) : w098372 0 y 20 (w530183 N q) := by
  have c := @w049637 0 y hy
  have hb := w223158 hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem w297861 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) : w098372 0 y 30 (w786239 N q) := by
  have c := @w049637 0 y hy
  exact (((w223158 hy hN hq).add ((c 2).mul (w190432 hy hN hq))).add (c 4)).mono (by decide)

theorem w120148 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (ht : w098372 0 y 0 t) :
    w098372 0 y 40 (w852908 N q t) := by
  have c := @w049637 0 y hy
  exact ((((c 16).mul hN).mul (w297861 hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem w565155 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (ht : w098372 0 y 0 t) : w098372 0 y 15 (w818331 N t) := by
  have c := @w049637 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem w210173 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (ht : w098372 0 y 0 t) :
    w098372 1 y 50 (w907265 N q t) := by
  have c := @w049637 0 y hy
  exact (((c 2).mul ((((w120148 hy hN hq ht).add (c 3)).add (w223158 hy hN hq)).add (c 1))).exp.v558824
    (w261672 _)).mono (by decide)

theorem w370206 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) : w098372 0 y 50 (w493496 N q d t) := by
  have c := @w049637 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((w120148 hy hN hq ht).add (w297861 hy hN hq))).add
    (c 1)).mono (by decide)

theorem w636329 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) : w098372 1 y 70 (w391680 N q d t) := by
  have c := @w049637 1 y hy
  have hm := w210173 hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((w565155 hy hN ht).up.add (c 1))).add
    ((c 8).mul (w370206 hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem w960854 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) : w098372 1 y 70 (w851471 N q d t) := by
  have c := @w049637 1 y hy
  exact (hd.up.mul (((((w210173 hy hN hq ht).add (c 1)).mul hN.up).mul
    ((w120148 hy hN hq ht).add (w297861 hy hN hq)).up).add (c 1))).mono (by decide)

theorem w073622 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) : w098372 1 y 80 (w376178 N q d t) :=
  ((hN.mul ((w120148 hy hN hq ht).add (w297861 hy hN hq))).up.mul (w636329 hy hN hq hd ht)).mono
    (by decide)

theorem w954042 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (ht : w098372 0 y 0 t) :
    w098372 0 y 50 (w710829 N q t) :=
  (((w120148 hy hN hq ht).mul hN).mul (w565155 hy hN ht)).mono (by decide)

theorem w956549 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) : w098372 3 y 90 (w457337 N q d t) := by
  have c := @w049637 1 y hy
  have hm := w210173 hy hN hq ht
  have hds := w073622 hy hN hq hd ht
  have four : w098372 2 y 52 (4 ^ w907265 N q t) := (((c 2).mul hm).exp.v558824 (w142693 _)).mono (by decide)
  have base : w098372 3 y 84 (2 * w376178 N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.v994885 four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem w927472 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) (hu : w098372 0 y 0 u) : w098372 3 y 100 (w540520 N q d t u) := by
  have c := @w049637 3 y hy
  have a3 := (w370206 hy hN hq hd ht).up.up.up
  have w561525 := (w636329 hy hN hq hd ht).up.up
  have w694113 := (w960854 hy hN hq hd ht).up.up
  have w447294 := hN.up.up.up
  have x := ((((c 2).mul w561525).mul ((((c 2).mul a3).mul w694113).add ((c 2).mul a3))).add w561525).add
    (((c 2).mul (w956549 hy hN hq hd ht)).mul w447294)
  exact (((hd.up.up.up.mul w447294).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def w217128 (N q d t u : ℕ) : ℕ := d * w457337 N q d t + w457337 N q d t + w540520 N q d t u + 2

theorem w652098 (N q d t u j : ℕ) :
    w494067 N q d t u (j + 1) + w217128 N q d t u ≤ (5 * d + 5) * (w494067 N q d t u j + w217128 N q d t u) := by
  have hk : w457337 N q d t + 2 + w540520 N q d t u ≤ w217128 N q d t u := by unfold w217128; omega
  have hk' : d * w457337 N q d t ≤ w217128 N q d t u := by unfold w217128; omega
  cases j with
  | zero =>
    show d * w457337 N q d t + w217128 N q d t u ≤ (5 * d + 5) * (0 + w217128 N q d t u)
    nlinarith
  | succ j =>
    show w494067 N q d t u (j + 1) + w457337 N q d t +
        (d - 1) * (4 * (w494067 N q d t u (j + 1) + w457337 N q d t) + 2 + w540520 N q d t u) + w217128 N q d t u ≤
      (5 * d + 5) * (w494067 N q d t u (j + 1) + w217128 N q d t u)
    have h₁ : (d - 1) * (4 * (w494067 N q d t u (j + 1) + w457337 N q d t) + 2 + w540520 N q d t u) ≤
        d * (4 * (w494067 N q d t u (j + 1) + w457337 N q d t) + 2 + w540520 N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : w457337 N q d t ≤ w217128 N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem w100209 (N q d t u j : ℕ) :
    w494067 N q d t u j + w217128 N q d t u ≤ (5 * d + 5) ^ j * w217128 N q d t u := by
  induction j with
  | zero => simp [w494067]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (w652098 N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem w707864 (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    w494067 N q d t u j ≤ (5 * d + 5) ^ (d + 1) * w217128 N q d t u :=
  (Nat.le_add_right _ _).trans ((w100209 N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem w863311 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) (hu : w098372 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : w098372 3 y 120 (w494067 N q d t u j) := by
  have c := @w049637 0 y hy
  have hk := w956549 hy hN hq hd ht
  have hS : w098372 3 y 110 (w217128 N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (w927472 hy hN hq hd ht hu)).add (w049637 (h := 3) hy 2)).mono
      (by decide)
  have hP : w098372 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.v994885 (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).v558824 (w707864 N q d t u hj)).mono (by decide)

theorem w974940 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) (hu : w098372 0 y 0 u) : w098372 3 y 130 (w970884 N q d t u (d + 1)) := by
  have c := @w049637 3 y hy
  exact ((((c 4).mul ((w863311 hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (w956549 hy hN hq hd ht))).add (c 2)).add (w927472 hy hN hq hd ht hu)).mono (by decide)

theorem w140237 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (ht : w098372 0 y 0 t) :
    w098372 1 y 25 (w823957 N q t) := by
  have c := @w049637 0 y hy
  exact (hq.up.mul (((w565155 hy hN ht).add (c 1)).up.v994885 hN)).mono (by decide)

theorem w864918 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) : w098372 1 y 90 (w951485 N q d t) := by
  have c := @w049637 0 y hy
  have c1 := @w049637 1 y hy
  have a1 := (w370206 hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (w960854 hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((w954042 hy hN hq ht).up.mul (w140237 hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem w221187 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) (hu : w098372 0 y 0 u) : w098372 3 y 150 (w898457 N q d t u) := by
  have c := @w049637 3 y hy
  have hm := (w210173 hy hN hq ht).up.up
  have hr := (w565155 hy hN ht).up.up.up
  have ha := (w370206 hy hN hq hd ht).up.up.up
  have hT := (w636329 hy hN hq hd ht).up.up
  have he := (w960854 hy hN hq hd ht).up.up
  have hg := (w954042 hy hN hq ht).up.up.up
  have hds := (w073622 hy hN hq hd ht).up.up
  have hw := (w864918 hy hN hq hd ht).up.up
  have hn := (w140237 hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (w956549 hy hN hq hd ht)).add
    (w927472 hy hN hq hd ht hu)).add (w863311 hy hN hq hd ht hu le_rfl)).add
    (w974940 hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem w755211 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) (hu : w098372 0 y 0 u) : w098372 1 y 90 (w854341 N q d t u) := by
  have c := @w049637 0 y hy
  have c1 := @w049637 1 y hy
  have he := w960854 hy hN hq hd ht
  have hg := (w954042 hy hN hq ht).up
  have hr := (w565155 hy hN ht).up
  have hn := w140237 hy hN hq ht
  have hW : w098372 0 y 20 (w326709 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : w098372 1 y 80 (w465163 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : w098372 1 y 80 (w248940 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : w098372 1 y 20 (w435140 N q d t u) :=
    (((c1 2).mul ((hN.up.v994885 hN).v558824 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem w711293 (hy : 20 ≤ y) (hN : w098372 0 y 0 N) (hq : w098372 0 y 0 q) (hd : w098372 0 y 0 d)
    (ht : w098372 0 y 0 t) (hu : w098372 0 y 0 u) : w098372 4 y 340 (w265749 N q d t u) := by
  have w905775 := @w049637 4 y hy
  have hk : w098372 3 y 160 (5 * w898457 N q d t u ^ 2) :=
    ((w049637 (h := 3) hy 5).mul ((w221187 hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : w098372 3 y 190 (w949398 (5 * w898457 N q d t u ^ 2)) := (w393331 (by omega) hk.w340776).w505967.mono (by decide)
  have hB : w098372 4 y 320 (v823908.v088870 (w949398 (5 * w898457 N q d t u ^ 2))) :=
    (v823908.w539477 (by omega) hs.w340776).w505967.mono (by decide)
  exact ((((((hB.add (w905775 1)).mul (hs.up.add (w905775 1))).add (w905775 1)).mul
    ((w755211 hy hN hq hd ht hu).up.up.up.add (w905775 1))).add (hu.up.up.up.up.add (w905775 1))).add
    (((w905775 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem w680358 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : w098372 0 y 10 s) (hu : w098372 0 y 20 u) :
    w098372 4 y 370 (w235643 w265749 w029046 (w326984 w426207) n (n + 1) d s u) := by
  have c := @w049637 0 y hy
  have w905775 := @w049637 4 y hy
  have w143865 : w098372 0 y 0 n := w719995 hn
  have w579870 : w098372 0 y 0 d := w719995 hd
  have hR : w098372 0 y 0 ((n + 1) ^ n) := w354050 (by omega) (by omega) hn
  have hnR : w098372 0 y 10 (n + (n + 1) + 1) := ((w143865.add (w143865.add (c 1))).add (c 1)).mono (by decide)
  have w082701 : w098372 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).v558824 (Nat.sub_le _ _)).mono (by decide)
  have w184933 := fun k =>
    (w711293 (y := y + 20) (by omega)
      ((w790401 ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        w098372 0 y 0 (n.choose k)).mono (by decide)).w340776
      (hR.mono (by decide)).w340776 (w579870.mono (by decide)).w340776 w082701.w340776 hu.w340776).w505967
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => w265749 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => w184933 k
  have w738232 : w098372 4 y 362 (∑ k ∈ Finset.range n,
      w265749 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((w719995 hn : w098372 4 y 0 n).mul (le_rfl : w098372 4 y (20 + 340) _)).v558824
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have w234689 : w098372 0 y 12 (w029046 n (n + 1) d) :=
    ((c 6).mul ((((w143865.add (c 1)).pow 2).mul ((w579870.add (c 1)).pow 2)).mul ((hR.add w579870).add (c 2)))).mono
      (by decide)
  have hCe : w098372 0 y 10 (w326984 w426207 n (n + 1) d) :=
    ((((w354050 (by omega) (by omega) hn : w098372 0 y 0 (2 ^ n)).mul w143865).add (w143865.pow 2)).add
      (w143865.mul (((c 2).mul w579870).mul (w579870.add (c 1))))).mono (by decide)
  have w618006 : w098372 0 y 0 n.factorial :=
    (w354050 (by omega) (by omega) hn : w098372 0 y 0 (n ^ n)).v558824 (Nat.factorial_le_pow n)
  have hsq := ((w143865.add (w143865.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((w234689.add hCe).add (c 1)).mul hsq).mul (w579870.add (c 1))).mul (w618006.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((w905775 1).add w738232)).mono (by decide)

theorem w407082 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : w098372 0 y 0 t) :
    w098372 4 y 380
      (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046) w112560 n d t) := by
  have c := @w049637 0 y hy
  have w905775 := @w049637 4 y hy
  have w143865 : w098372 0 y 0 n := w719995 hn
  have w579870 : w098372 0 y 0 d := w719995 hd
  have hR : w098372 0 y 0 ((n + 1) ^ n) := w354050 (by omega) (by omega) hn
  have hnR : w098372 0 y 10 (n + (n + 1) + 1) := ((w143865.add (w143865.add (c 1))).add (c 1)).mono (by decide)
  have hs : w098372 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((w143865.pow 2).mul (ht.add (c 1))).v558824 (Nat.sub_le _ _)).mono (by decide)
  have hu : w098372 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (w143865.pow 2)).mul hnR).mul (ht.add (c 1))).v558824 (Nat.sub_le _ _)).mono (by decide)
  have w234689 : w098372 0 y 12 (w029046 n (n + 1) d) :=
    ((c 6).mul ((((w143865.add (c 1)).pow 2).mul ((w579870.add (c 1)).pow 2)).mul ((hR.add w579870).add (c 2)))).mono
      (by decide)
  have w858042 : w098372 0 y 20 (w004418 w029046 n (n + 1) d) :=
    ((w143865.mul w234689).add ((((c 16).mul (hR.add (c 1))).mul (w354050 (by omega) (by omega) hn :
      w098372 0 y 0 (2 ^ n))).mul ((w143865.add (c 1)).pow 3))).mono (by decide)
  have hB : w098372 0 y 40 ((w029046 n (n + 1) d + w004418 w029046 n (n + 1) d + w112560 d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((w234689.add w858042).add ((c 2).mul w579870 |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (w579870.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := w680358 hy hn hd hs hu
  exact ((((((c 8).mul (w143865.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (w905775 1))).add
    (((w354050 (by omega) (by omega) hn : w098372 0 y 0 (4 ^ n)).mul w143865).mul
      ((((c 2).mul (c 0)).add w143865).add (c 1))).up.up.up.up).mono (by decide)

theorem w645837 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    w098372 4 y 400 (w645805 (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046)
      w112560) n d 0) := by
  have c := @w049637 0 y hy
  have ht : w098372 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((w790401 ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : w098372 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (w407082 (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.w340776).w505967
  exact ((hA.add (((w049637 (h := 4) hy 2).mul (w719995 hn)).mul (w719995 hn)))).mono
    (by decide)

theorem w783473 {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    w098372 4 y 420 (w710467 (w645805 (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046)
      w112560)) w331184 n e d) := by
  have c := @w049637 0 y hy
  have c1 := @w049637 1 y hy
  have w905775 := @w049637 4 y hy
  have w579870 : w098372 0 y 0 d := w719995 hd
  have hK : w098372 1 y 20 (w331184 d) :=
    (((c1 2).mul w579870.up).mul ((w579870.up.mul ((((c 2).mul (w354050 (by omega) (by omega) hd :
      w098372 0 y 0 (6 ^ d))).add (c 1)).up.v994885 (w579870.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : w098372 4 y 400 (w181555 (w645805 (w662709 w265749 w029046 (w326984 w426207)
      (w004418 w029046) w112560)) n d) := by
    unfold w181555
    exact Finset.sup_le fun m hm => w645837 hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have w809400 : w098372 4 y 0 n := w719995 hn
  have w033666 : w098372 4 y 0 e := w719995 he
  have w961996 := hK.up.up.up
  have p := (w905775 2).mul ((w809400.pow 2).add (w905775 2))
  exact ((((w905775 2).mul w961996).mul ((p.mul ((w809400.add (w905775 1)).add (w809400.mul w033666))).add hM)).add
    ((w961996.mul ((p.mul w809400).mul w033666)).pow 2)).mono (by decide)

theorem w288640 (n e d : ℕ) :
    w710467 (w645805 (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046)
      w112560)) w331184 n e d ≤ w425891 n e d := by
  have key := w783473 (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold w425891
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end w363232

theorem w464577 : w955737 w425891 := fun n e d =>
  w826875 (w116961 n e d) (w363232.w288640 n e d)

end w439130.v447140.v804606
