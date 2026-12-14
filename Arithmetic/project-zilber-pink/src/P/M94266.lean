import P.M94434

set_option autoImplicit false
noncomputable section
namespace w399838.w463310
open Matrix w581521 w581521.w063846 v999912 Filter

theorem w072818 {c t : ℕ} (B : w524132 t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (w676590 10 (w693945.ad B h (w693945.v381367 l))).trans_eq (w693945.w400815.trans (congrArg (A · t) (by ring)))
theorem w609006 {c t : ℕ} (B : w524132 t) (l : c ≤ t) : v023688 (w733626 fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : w733626 _ t ≤ _ := w072818 B l 99
  unfold v023688
  generalize w733626 (fun t => A 10 (t + c)) t = y at h ⊢
  rw [w733626, ← Function.iterate_mul]
  refine (w072818 B l _).trans ((J.w424496 6 _ _).trans (J.v104270 7 ?_))
  rw [← mul_assoc]
  exact (w693945.ad B (w693945.v381367 le_rfl) (w693945.v665522 B (w693945.w220534 B (by decide)) h)).trans ((J.w424496 6 _ _).trans
    (J.v104270 7 (w693945.ad (j := 0) B le_rfl (w693945.w220534 B (by decide)))))

theorem w319210 (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (F S) : w783755 F S := fun w504903 li ac g w597550 ge w857745 re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (w597550 D).2.symm
  obtain ⟨K, ζ, z, b₀, w277002, i⟩ := w857745 D M R sd l
  have r := J.v124077 g.tow265480
  have B : w524132 (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (w693945.w743159 h).trans (g.le x)
  have w544219 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.w085608 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have w747348 : F R ≤ b := hb ▸ w693945.v381367 le_rfl
  have w583709 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have w462446 : F b ≤ w733626 F R := (g.mono w583709).trans (J.w844177 g.tow265480 (a := 3) (by decide) R)
  have B' : w524132 b := B.trans w747348
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.v585129 g.tow265480 R)
  have w582664 : w224615 D b := have e := (r R).trans w747348
    ⟨B', ⟨n1.trans w747348, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := w414867 D.n b
  refine ⟨J.v585129 (J.w308532 g.tow265480) R, PP, 1 / b, p1.trans (((w693945.w857491 B' (w693945.ad B' (w693945.v665522 (j := 0) B' (w693945.w220534 B' (by decide)) le_rfl)
    (w693945.w220534 B' (by decide))) (w693945.v665522 B' (w693945.v381367 (n1.trans w747348)) (w693945.v381367 (n1.trans w747348)))).trans (fa _ (by decide))).trans w462446),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, w394210 (w504903 D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd w747348).1
      (ac D _ K M 1 _ _ b i (hb ▸ w676590 3 w277002)) P ((p2 P).1 m)) (w906350 ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, w823203⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (w234091.w912113 (one_dvd _) a)
    exact ⟨_, w823203, _, (p2 _).2 (w023416 (w096359 (w988733 t1) u) (hb ▸ w693945.v665522 B (w693945.v381367 n1) (w693945.v665522 B (w693945.v381367 le_rfl) (w693945.v381367 le_rfl)))),
      v286093.w963817 t⁻¹ γ y ▸ w272269 (w399838.F.w226393.w136935 (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 w747348))⟩
  · obtain ⟨q, k⟩ := ((w924829 D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b w582664).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w462446) (sq_nonneg _)), k.2⟩
  · exact (w609006 B' w747348).trans ((w544219 _).trans ((g.mono ((w544219 _).trans (g.mono ((fa _ (by decide)).trans (g.mono w583709))))).trans
      (J.w844177 g.tow265480 (a := 5) (by decide) R)))

theorem w811648 : w629973 := fun w504903 li ac ge i0 re w222901 D C M M0 w654583 => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 w654583
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨w747348, -⟩, w583709, w462446, w810668⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, w421579 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le w462446
  choose E e using fun P => w222901 D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (v023688 (w733626 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, w560602⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (w560602 P m) (sq_nonneg _)), k.2⟩,
      w394210 (w504903 D M _ _ _ M0 w654583 (C.base M M0 w654583).1 s ζ F b f w747348 (ac D C K M s ζ _ b i w583709) P (w810668 P m)) (w906350 a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, w272269 w ((one_div_le p c0).2 w462446)⟩

end w399838.w463310
