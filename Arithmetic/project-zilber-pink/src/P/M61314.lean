import P.M72322
import P.M07551
import P.M62718

set_option autoImplicit false
namespace w228282.w018871
open w810138 w056784 w299695
open w299695.U (w118797)

theorem w568829 {m x k n a : ℕ} (w279451 : w524132 x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.w435526 n a).trans (U.A.v602622 w279451 (Le.add (Le.v570375 h) (Le.mul Le.v952775 (Le.v570375 hn)))).v350253
theorem w939485 {m x k g r M : ℕ} (w279451 : w524132 x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (w247873 g r M)) := (w056784.v542856.w873003 g r M).trans (U.A.v602622 w279451 (Le.mul
      (Le.add (Le.mul (Le.v570375 hr) (Le.v570375 hr)) Le.v952775) (Le.pow (Le.v570375 hM) (Le.add (Le.v570375 hg) (Le.v570375 hg)))))

theorem w227120 (lm : ∀ g M, v080436 7 g M → w779333 g M ∧ w464435 g M) (eq : w344132) (z : w133879) (w001209 : w851296) (key : w369628) {g r M : ℕ} (lv : v080436 9 g M)
    (e : ℕ) (V : Set (w300491 (g + r))) (hV : w734571 M V) (he : w992178 (co M) (w293545 M V) e V) : w547341 M (ack 6 (e + (M + r) + 40)) V := by
  have w279451 : w524132 (e + (M + r)) := lv.w744622.mono (by omega)
  have w285131 := lv.w131021
  have w379932 : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.v570375 (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.v570375 (by omega)
  have w008801 : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.v570375 (by omega)
  have w804753 : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.v570375 (by omega)
  generalize e + (M + r) = x at w279451 w379932 xM w008801 w804753 ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.v570375 (h.trans w279451)
  have w106960 : U.A 0 x 2 (Fintype.card (w247873 g r M)) := w939485 w279451 w008801 w804753 xM
  obtain ⟨j, hj, xj⟩ : ∃ j, v665522 (Fintype.card (w247873 g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.v602622 w279451 (Le.add (Le.add (Le.mul (Le.v570375 w106960) (Le.pow (Le.add (Le.v570375 w379932) Le.v952775)
      (Le.add (Le.v570375 w106960) Le.v952775))) (Le.pow (Le.add (Le.v570375 w008801) (Le.v570375 w804753)) Le.v952775)) (Le.v952775 (a := 1)))⟩
  have w915862 : U.A 0 x 6 (g * j) := U.A.v602622 w279451 (Le.mul (Le.v570375 w008801) (Le.v570375 xj))
  have xR : U.A 0 x 6 (r * j) := U.A.v602622 w279451 (Le.mul (Le.v570375 w804753) (Le.v570375 xj))
  have w394176 : U.A 0 x 8 (g * j + r * j) := U.A.v602622 w279451 (Le.add (Le.v570375 w915862) (Le.v570375 xR))
  obtain ⟨N, w763874, d1, w079641⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ v080436 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.v602622 w279451 (Le.mul (Le.v570375 xM) (Le.v576702 (Le.v570375 (w568829 (k := 8) w279451 (nm 9 (by norm_num))
      (U.A.v602622 w279451 (Le.add (Le.v570375 w915862) Le.v952775)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.v375454 w079641.1 d1
  have w023526 : U.A 0 x 16 (E 95 N) := w568829 w279451 (nm 95 (by norm_num)) w763874
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨w023526, (U.A.v602622 (k := 14) w279451 (Le.add (Le.v570375 w008801) (Le.v570375 w804753)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (w633640 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := w568829 w279451 (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have w629889 : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    w568829 (k := 22) w279451 (U.A.v602622 (k := 20) w279451 (Le.mul Le.v952775 (Le.add (Le.pow (Le.v570375 w394176.mono) Le.v952775) Le.v952775)))
      (w568829 w279451 (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (w079641.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up w379932)
    (up w763874.mono) (up w106960.mono) (up (w939485 w279451 w008801 w804753 w763874).mono) (up (w939485 w279451 w915862.mono xR.mono w763874).mono) q
    ((w633640 3 R).trans (w633640 _ _)) hV he fun w hw => w001209 z _ N w079641 (lm _ N (w079641.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up w023526).trans (w633640 3 R), (up w394176.mono).trans (w633640 3 R)⟩ (hw.trans (w848451 (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (w568829 w279451 (nm 6 (by norm_num)) w629889).mono, h2⟩, h3⟩, h4⟩

theorem w562921 (l : w326116) (fb : w920562) (w573453 : w865545) : w558483 := by
  intro lm eq dg z w001209 key w730706 g M lv r δ V hV
  obtain ⟨bM, w180261, s⟩ := w573453 g M lv
  have w285131 := lv.w131021
  have w279451 : w524132 (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, w104601, d2⟩ := w472684 (r := r) l fb (lm g M w180261).1 (w279451.E 95)
    ⟨w689939 95 (Nat.le_add_right _ _), w718892 95 (Nat.add_le_add_right w285131 r)⟩
  have w355749 := (w279451.E 95).E 1
  have d := w886097 e d2 ((dg g M w180261 r ⊥ D _ w104601 _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ w104601.1))
  rw [show D.w357546 = F.w357546 (co M) from w122194 e d2 _] at d
  have t := w730706 g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M w180261).1 (w355749.E 31)
    (w718892 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le w104601.2.1)))
    (A.w992178.mono d (v791119 w355749 (Le.pow (Le.add (Le.v570375 (up le_rfl)) Le.v952775) (Le.v570375 le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (w227120 lm eq z w001209 key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [w579519, w579519, add_assoc δ]
  clear t d w355749 w104601
  generalize M + r = x at w279451 ⊢
  have it : ∀ y, w524132 y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y w739879 my n => by
    induction n with
    | zero => exact U.A.v570375 le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.w926895 w739879 (U.A.v602622 w739879 (Le.add (Le.add (Le.v570375 (U.A.w926895 w739879 ih)) (Le.v570375 (U.A.v570375 my))) Le.v952775)).v350253
  have w007793 : w524132 (δ + x) := w279451.mono (Nat.le_add_left _ _)
  have w698452 : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    w568829 w007793 (U.A.v570375 (le_trans (by norm_num) w007793)) (U.A.v570375 (Nat.le_add_left _ _))
  have lb := w633640 (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at w698452 lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (w633640 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (w279451.mono my) my (b + 2)
  refine (U.A.v602622 (w279451.mono my) (Le.mul (Le.v570375 h0) (Le.v570375 h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.v602622 w007793 (Le.add (Le.add (Le.v570375 (U.A.v570375 (Nat.le_add_right δ x))) (Le.v570375 (U.A.w926895 w007793 w698452)))
      (Le.add (Le.mul Le.v952775 (Le.add (Le.v570375 w698452.mono) Le.v952775)) Le.v952775))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := w007793; omega⟩
  rw [hw] at h2 ⊢
  refine w118797 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (w118797 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end w228282.w018871
