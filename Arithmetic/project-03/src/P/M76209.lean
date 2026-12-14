import P.M96370
import P.M01656
import P.M15024

namespace w439130.v447140.v804606
open w439130.E.w980052
open w351061 (w719260)

def w494064 (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace w363232
section
variable {y h c c' a n d t k H D : ℕ}

theorem w815285 (h x : ℕ) : w719260 (h + 1) x = w719260 h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [w719260, ih, w719260]

theorem w907974 (ha : w098372 (h + 1) y c a) : w098372 h (2 ^ (y + c)) 0 a := by
  rwa [w098372, add_zero, ← w815285]

theorem w234813 (ha : w098372 h (2 ^ (y + c)) c' a) : w098372 (h + 1) y (c + c') a := by
  rw [w098372, w815285, ← add_assoc]
  exact ha.trans (w834081 (h + 2) (w808776 1 (y + c) c'))

theorem w439549 {f : ℕ → ℕ} (hf : ∀ i ≤ n, w098372 h y c (f i)) : w098372 h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem w546936 (ha : w098372 h y c a) : w098372 (h + 1) y (c + 2) a.factorial :=
  ((ha.up.v994885 ha).v558824 (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem w723661 (hd : d + 1 ≤ y) : w098372 0 y 2 (w026530 d) := by
  rw [w026530, mul_pow]
  exact ((w354050 (by omega) (by omega) hd : w098372 0 y 0 (2 ^ (d + 1))).mul
    (w354050 (by omega) (by omega) hd : w098372 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem w546360 (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : w098372 0 y 20 (w684830 k H d) := by
  have c := @w049637 0 y hy
  have w450000 : w098372 0 y 0 k := w719995 hk
  have H0 : w098372 0 y 0 H := w719995 hH
  exact (w450000.mul (((((c 8).mul (w450000.pow 3)).mul (H0.add (c 1))).add ((w723661 hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem w099606 {m : ℕ} (hd : w098372 0 y 0 d) (hn : w098372 0 y 0 n) (hm : w098372 0 y 2 m) (hD : w098372 1 y 50 D)
    (ha : w098372 0 y 30 a) : w098372 3 y 100 (w055708 d n m D a) := by
  have c1 := @w049637 1 y hy
  have c2 := @w049637 2 y hy
  have w915672 := @w049637 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : w098372 1 y 60 ((2 * w518697 n D) ^ n) := (((c1 2).mul (side.add (c1 1))).v994885 hn).mono (by decide)
  have T : w098372 1 y 65 (w958964 n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : w098372 2 y 80 (w084524 n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).v994885 T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : w098372 2 y 90 (w439661 ((2 * w518697 n D) ^ n) (w958964 n D) (w084524 n m D a)) :=
    (((w546936 N).mul ((T.add (c1 2)).up.v994885 N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((w915672 3).v994885 (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem w372775 (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : w098372 0 y 20 a) : w098372 4 y 150 (w748694 n d a) := by
  have c := @w049637 0 y hy
  have c1 := @w049637 1 y hy
  have w915672 := @w049637 3 y hy
  have w905775 := @w049637 4 y hy
  have n0 : w098372 0 y 0 n := w719995 hn
  have d0 : w098372 0 y 0 d := w719995 (by omega)
  have L := w723661 hy hd
  have ν : w098372 0 y 24 (2 * a * w026530 d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : w098372 0 y 30 (2 * a + 2 * a * w026530 d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have w146612 : w098372 1 y 12 (w601773 d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).v994885 (d0.add (c 1)))).mono (by decide)
  have rel : w098372 1 y 40 (w803121 n d (2 * a * w026530 d)) :=
    ((((((n0.mul ν).up.mul w146612).add ((c 2).mul n0).up).add (c1 2)).v994885 n0).add (c1 1)).mono (by decide)
  have par : w098372 1 y 50 (w684701 n (w803121 n d (2 * a * w026530 d))) :=
    ((w546936 n0).mul ((rel.add (c1 1)).v994885 n0)).mono (by decide)
  have δ := w099606 hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).v994885 (d0.mul e))).up.up.mul δ).add (w915672 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((w905775 3).v994885 (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (w915672 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((w905775 4).mul E).mul
    ((((w915672 2).mul R).add (w915672 1)).v994885 n0.up.up).up).add (w905775 1)).add (w905775 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → w098372 0 y 0 t → w098372 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → w098372 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → w098372 1 y 20 (K d))
include hS hR hK

theorem w692910 (hn : n ≤ y) (hd : d ≤ y) (ht : w098372 1 y 40 t) : w098372 5 y 450 (w795934 S R K n 0 d t) := by
  have c1 := @w049637 1 y hy
  have w383179 := @w049637 5 y hy
  have n1 : w098372 1 y 0 n := w719995 hn
  have d1 : w098372 1 y 0 d := w719995 hd
  have K1 := hK d hd
  have q : w098372 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : w098372 5 y (50 + 380) (w458515 S n d t) := w439549 fun m hm =>
    w234813 (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (w907974 q))
  have r : w098372 4 y 420 (w769352 R n 0 d) := w439549 fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((w383179 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (w383179 1)
  exact (((first.up.up.up.up.add second).add r.up).add (w383179 1)).mono (by decide)

theorem w235804 (hn : n ≤ y) (hd : d ≤ y) (ha : w098372 0 y 20 a) (hD : w098372 0 y 20 D) :
    w098372 5 y 460 (w493020 (w795934 S R K) n d a D) := by
  have c := @w049637 0 y hy
  have c1 := @w049637 1 y hy
  have n0 : w098372 0 y 0 n := w719995 hn
  have d0 : w098372 0 y 0 d := w719995 hd
  have G : w098372 1 y 32 (2 * w230892 d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).v994885 (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : w098372 1 y 40 (2 * w230892 d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := w439549 fun m (hm : m ≤ n) => w692910 hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (w049637 hy 1)).mono (by decide)

theorem w461962 (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    w098372 5 y 470 (w114975 (w795934 S R K) w645293 k H) := by
  have c := @w049637 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine w439549 fun d hd => ?_
  have d0 : w098372 0 y 0 d := w719995 (by omega)
  have a := w546360 (d := d) hy le hH (by omega)
  have D : w098372 0 y 20 (w645293 k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((w719995 le).mul (w719995 hH)))).mono (by decide)
  have s := w439549 fun n (hn : n ≤ k) => (w235804 (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (w372775 (d := d) hy (hn.trans le) (by omega) a).up
  exact ((w723661 (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (w049637 hy 1))).mono (by decide)

omit hy hS hR hK in
theorem w556316 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    w707927 A C k H ≤ w114975 A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem w995755 (hd : d ≤ y) : w098372 1 y 20 (w331184 d) := by
  have c := @w049637 0 y hy
  have c1 := @w049637 1 y hy
  have d0 : w098372 0 y 0 d := w719995 hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (w354050 (by omega) (by omega) hd :
    w098372 0 y 0 (6 ^ d))).add (c 1)).up.v994885 (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem w607094 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = w719260 h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, w719260]

theorem w462195 {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → w098372 0 y 0 t → w098372 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → w098372 4 y 420 (R n 0 d)) (k H : ℕ) :
    w114975 (w795934 S R w331184) w645293 k H ≤ w494064 k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := w461962 (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => w995755 hy)
    (by omega) (by omega)
  rw [w494064, w607094, w719260, w719260, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end w363232

theorem w994191 : w438141 w494064 ∧ w682054 w494064 := by
  obtain ⟨threshold, finite⟩ := w843925 _ _ (w019465 w582772
    w116961 w011300 w383989 w710639
    w542696 w333685) w555761
  have le := w363232.w462195
    (S := w662709 w265749 w029046 (w326984 w426207) (w004418 w029046) w112560)
    (R := w710467 (w645805 (w662709 w265749 w029046 (w326984 w426207) (w004418 w029046)
      w112560)) w331184) (fun _ _ _ _ => w363232.w407082)
    fun _ _ _ hy hn hd => w363232.w783473 hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((w363232.w556316 _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end w439130.v447140.v804606
