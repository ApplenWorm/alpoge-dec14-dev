import P.M54376
import P.M85627
import P.M58352
import P.M74584
import P.M85176

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace w399838.w561525.w523430
open w581521 w399838.K Matrix MvPolynomial Filter Topology w632733.K
open W (v426578 w039537)
open w337339 (hom)
variable {D : w063846} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {y₀ : w295602 D.n ℝ}
  {η : w295602 D.n ℝ → Fin r → ℂ} {𝒞 : w295602 D.n ℝ → Prop}
open w337339 (w345994 w899098 w537612 hb w408068)
open w926680.J (w182496 w441847)
structure w947202 : Prop where
  (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) (w925231 : w006228) (it : v568754.w299484) (ho : v568754.w444342) (w059037 : w632733.w363655) (ja : w632733.w412175)
  (pr : w926680.w487890) (id : w240050.w291498) (dg : w577989) (li : w922431)
variable {F : ℕ → ℕ}
theorem w068880 (w654583 : 3 ∣ M) (h : v568754.w654877 D M η w) : w806956 D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (w414554 a w654583); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem v157470 (g : w265480 F) {R : ℕ} (z : w524132 R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, w524132 (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => w429721 g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (w429721 g i.zero_le R),
    fun i _ h => ((w599283 h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem v115716 {e N K : ℕ} (z : w524132 Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : w219439 (w407511 z) e 0 := ⟨a⟩
  have : w219439 (w407511 z) w 0 := ⟨b⟩
  have : w219439 (w407511 z) r 0 := ⟨c⟩
  have : w219439 (w407511 z) N 0 := ⟨d⟩
  have : w219439 (w407511 z) K 0 := ⟨k⟩
  ⟨w294069 z _, w294069 z _, w294069 z _, w294069 z _, w294069 z _, w294069 z _, w294069 z _⟩
theorem w325679 (H : w947202) (w173738 : w412022 (A 20)) (g : w265480 F) : w580855 F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, w097175, w702372, w222901, w774495, la, li⟩ := v157470 g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => w702372.ge.trans (w097175 i.zero_le)
  have sd := fun i => w892406 q.sd (b.trans (lb i))
  have w247127 := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, v426578 D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.w059037 hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, w145145 D (L 2) y := by_contra fun n => one_ne_zero (w345994 H.lv g q b m (Nat.zero_le _) (w513202 1)
    (fun y c => absurd ⟨y, by rwa [w222901, w222901, w702372]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, w962180⟩ := w173738 D _ y₀ (sd 2) c₀
  replace a1 : w599178 (L 5) α := w412931 a1 (by rw [li 5, li 2]; exact (w349825 g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := v475459 c H.ja w962180.1.1 (fun i k => v745907 (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (w207064 (D := D))
  have m1 : v080436 (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (v115716 (w774495 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((w050323 (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (w247127 6)
  rw [← w222901] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, w624511, w886459, -⟩ := v115716 (w774495 8) (e1 8) (w247127 8) (r1 8) le_rfl le_rfl
  have w497427 := la 8 1 (by omega)
  have w302158 : ∀ k ≤ A 1 (L 9), ∀ f, D.w387038 (M * q₀) k f → (∀ y, w145145 D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [w222901, w222901]
    exact w345994 H.lv g q (b.trans (lb 9)) (w962210 m1 (w097175 (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (w222901 9))) a
  have im := fun y => w729444 (y := y) c H.w925231 m.1 m.2.1 u.2
  have d1 := w068880 m.2.1 u.2
  have t : ∀ f : w295602 D.n ℝ → Fin r → ℂ, (∀ i, D.w387038 (M * q₀) w (f · i)) → w806956 D w f → (∀ y, w145145 D (L 11) y → w119390 (L 13) (f y)) →
      w309431 D (w123946 (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (w537612 H.lv H.w925231 H.it H.ho (𝒞 := w145145 D (L 11)) m1.1 (w774495 14)
    ⟨(le_of_add_le_right l').trans (w097175 (by omega)), le_trans (by decide) (w774495 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact w638585 (x i) a) (by rw [mul_one]; exact w473835 y a0)
    (fun k p => w302158 k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (v115716 (w774495 9) (e1 9) (w247127 9) (r1 9) le_rfl (a7.trans (w097175 (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (w097175 (by omega)) x p).mono ((w222901 11).ge.trans (w097175 (by omega))),
      (w450825 (w774495 13) (a7.trans (w097175 (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => w203318 p (la 14 4 (by omega))
  obtain ⟨k, w450000, w636601⟩ := w802733 (w774495 15) a0 ⟨a7.trans (w097175 (by omega)), (le_of_add_le_right l').trans (w097175 (by omega))⟩
    (t η (fun i => w414554 (w162713 u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((w222901 11).ge.trans (w097175 (by omega))))
    (t (fun y i => δ y ^ w * η (w039537 α y) i) (fun i => h.w357546 M w _ (w162713 u.2 i)) (w625910 c H.ja w962180.1.1 h u.2.1 (fun i => (w162713 u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (w441847 H.lv p) (w182496 a)) fun y p => w408068 ((v _ (lb 12) _ ((w294870 H.w924829 H.w599009 H.w059456 (sd 11)
        w962180.1.1 (w412931 a1 (w097175 (by omega))) p).mono (la 11 1 (by omega)))).mono (w222901 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have w236176 := w497427.trans (w097175 (show 9 ≤ 16 by omega))
  refine (v537254 (𝒞 := w145145 D (L 11)) (Δ := L 8) c H.id H.pr (w774495 16) m.1 m.2.1 u.2 h q0 w450000 (c₀.mono (w097175 (by omega))) w962180.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 w962180) I₀ n₀ rfl rfl ⟨s1.trans w236176, s2.trans w236176, w247127 16⟩ ⟨r1 16, w624511.trans w236176, w886459.trans w236176⟩
    (fun k n f x y => w222901 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (w157467 (w441847 H.lv m1.1) ((w899098 g (sd 6) m1).trans (w222901 6).ge)) (fun i => w182496 (x i)) y)
    (fun k p => w302158 k (p.trans (v115716 (w774495 9) (e1 9) (w247127 9) (r1 9) (s2.trans w497427) (w624511.trans w497427)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (w636601 y p.1.1 ((v' _ (w097175 (by omega)) y p).mono ((w222901 11).ge.trans (w097175 (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => w203318 (x.2.1 i) (la 15 3 (by omega)), fun i => w203318 (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => w203318 p ?_
  exact ((w541192 2 9 _).ge.trans ((w676590 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((w097175 (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem w360317 (w925231 : w006228) (w059037 : w632733.w363655) (pr : w926680.w487890) (w744003 : w831318) (g : w265480 F) (wr : w580855 F) : w946095 F := fun D R q hs B b M m lv m0 w734432 => by
  obtain ⟨w, r, η, w383109, l, u, v⟩ := hs B b M m lv m0 w734432
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, c⟩ := ex w059037 hβ
  have w528889 := w963061 g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans w528889) M w r η β (w962210 lv w528889) l u (v.mono le_rfl w528889) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := w689369 w744003 lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    w788416 (pr D M w r η β I lv.1 lv.2.1 (w162713 u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.v778588 D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (w729444 c w925231 lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : w524132 (F B) := le_trans (le_trans q.sd.1 b) w528889
  have e1 : v426578 D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (w892406 q.sd (b.trans w528889)).2.1.1
  obtain ⟨-, -, -, w624511, w886459, -⟩ := v115716 z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := w561525.w214441 1 (F B)
  have nn : ∀ x, F^[102] x ≤ w733626 (w733626 F) x := fun x => (w429721 g (by norm_num) x).trans_eq (congrFun (w433148 F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, w383109.mul_right _, ((Nat.add_le_add_left n1 _).trans (v115716 (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) w886459 w624511).2.2.2.2.2.2).trans (((w541192 1 1 _).trans_le ((w599283 (by omega) _).trans (g.le _))).trans
      ((w429721 g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, w097175, -, w222901, w774495, la, li⟩ := v157470 g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, w118748, σ1⟩ := v B' b' y p
  have w456038 : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have w630743 := (w624511.trans ((w676590 1 w456038).trans (la 1 1 (by omega)))).trans (w097175 (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans w456038).trans (w097175 x))
  have : ∀ a : _ ⊕ (Fin (w * (v426578 D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (v426578 D + 1) + 1) ∧
      v071449 (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (w630743.trans (w097175 (by omega))),
    fun μ => w203318 ((e I).2.1 μ) (((w045524 g 100 b').trans_eq (li 100).symm).trans (w097175 (by omega)))⟩) fun I => ⟨w990506 I, w060607.w172116
        (w060607.w791833 (r1 100 (by omega)) (by simpa using w630743) fun l _ => w060607.w913296 (le_trans (by decide) (w774495 100)) _)
          ((((w407511 (w774495 100)).v512875 0 8).trans (w102175 _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (v426578 D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ w118748) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact w203318 (w770556 (w774495 101) (r1 101 (by omega)) (this _).2 fun i => w203318 (σ1 i) ((li 1).ge.trans (w097175 (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end w399838.w561525.w523430
