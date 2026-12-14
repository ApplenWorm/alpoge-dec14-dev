import P.M94039
import P.M12598
import P.M29868
import P.M72383

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w228282.w556393.w528960 (l : w228282.w326116) {g r R : ℕ} (hB : w299695.w524132 R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : w810138.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ w228282.w155687 A)
    {N : ℕ} (n : w299695.E 9 R ≤ N) : w228282.w117227 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := w729243 l.w057649 _ (w141596 hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact w684163 (w799569 this (le_trans (w299695.up (w299695.v791119 hB (pf.val w299695.Le.v952775).mono)) n))
namespace w837530.w740639
open w581521 w175273 w175273.w915989 w175273.w892357 Matrix
open w810138 (w478944)
open w399838 (w524132 w265480 w671894 w224615 w733626)
variable {F : ℕ → ℕ} {S : w911996}
theorem w532089 {D : w063846} {R R' : ℕ} (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => w399838.w060607.w758391 (h.2.2 j) l⟩
theorem w031811 (x : w037870) {D : w063846} (C : D.v410370) {M : ℕ} (m0 : 0 < M) (w894543 : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.w499190 M) :
    w478944 (C.θ M y) (C.θ M (v089970 γ y)) :=
  ((C.base M m0 w894543).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem w603348 (a : w481439) (x : w037870) (y : w281848) (w113447 : w228282.w928204 8) (fa : ∀ g M, w056784.v080436 8 g M → ∀ i : w529675 g M, Nonempty (w417289 S i)) (w779923 : w265480 F)
    (nm : w399838.w451509 F S) (pd : w019768 F) (ht : w943260 F S) : w510712 F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨w785716, w563522, w763186, w392112, w439196⟩
  obtain ⟨b, hg, hr, hM⟩ := w056784.w863139.w641148 lv w785716.1
  have m0 := lv.1
  have w894543 := w043570 lv
  have l1 := (w576097 w779923 R).le
  have w079641 := (w576097 w779923 (F R)).le
  obtain ⟨_, _, go⟩ := w113447 g M lv
  have w841755 := a.b.w860498 g r M _ _ go
  obtain ⟨E', e', h', w427734⟩ := pd _ _ R w763186 w392112
  obtain ⟨U, u1, w780697, w991243⟩ := v930599 B.w938532 h'
  obtain ⟨α, a1, a2, a3⟩ := w280084 B.w938532
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.w556812 g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.w079153 g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.w176739 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').v687841 (p.1, B.v687841 p) ∈ w398963 U := fun p => (w991243 _ _ _).2 rfl
  have w674330 : ∀ p ∈ B.X r, (B.up h').v687841 (p.1, B.v687841 p) ∈ E'.X := fun p u => w105584 (B := B.up h') (p := (p.1, B.v687841 p)) ⟨u.1, w105584 u⟩
  have W : ∀ z, z ∈ v460018 (B := B.up h') (𝔭, U) (o.1, B.v687841 o) ↔ ∃ p ∈ B.X r, z = (p.1, B.v687841 p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨w456038, w475049, w303567⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := w234091.v747052.w738141 (e := B.e) z
      obtain rfl : B.π (w228282.v918804 T) = c := (w991243 _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 w303567)
      exact ⟨(T, d), ⟨w456038.1, ((B.w938532.2.1 _ _).1 ((h'.2.1 _ _).1 w475049).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, w674330 p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨w785716.1.1.trans l1, w785716.1.2.trans l1⟩, w785716.2.1.trans l1, fun i => (w785716.2.2.1 i).trans l1,
    w228282.w556393.w799569 w785716.2.2.2 l1⟩, w532089 w392112 l1, w532089 w763186 l1, w427734, fun i j k => w399838.w060607.w758391 (w439196 i j k) l1⟩ (𝔭, U) (o.1, B.v687841 o)
    ⟨(hp' _ m.1).1, w674330 o m, u1, i0 o⟩ ⟨w228282.w556393.w528960 a.l b hg hr hp (w029068 w779923 (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), w780697⟩
  have w910977 : w399838.v080436 M R := ⟨m0, w894543, hM⟩
  have v3 : w399838.v080436 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, w399838.w436018 ℝ R (0 : w295602 n ℝ) := fun _ _ => w399838.w060607.w031921 (le_trans (by decide) b)
  have G := nm.w779923 _ _ α 0 M M R w392112 w563522 w910977 w910977 (a2 R b) (z0 _) a1
  have G' := nm.w779923 _ _ 1 0 M 3 R w392112 w392112 w910977 v3 (fun i j => by rw [one_apply]; exact w031092 b _) (z0 _)
    (w251442 (fun x => by simp) fun y u => (w429480 y).symm ▸ u)
  have c : ∀ {D N}, w224615 D R → w399838.v080436 N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans w079641)
  have K := w427107 w779923 (b.trans (l1.trans w079641)) ((w056784.R.w286677 b hg hr hM).trans ((w029068 w779923 (m := 0) b le_rfl).trans w079641))
    ((Fintype.card_fin _).trans_le (w785716.2.1.trans (l1.trans w079641))) (c w563522 w910977) (c w392112 v3) (c w392112 w910977) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((w785716.2.2.1 i).trans (l1.trans w079641))) H (w399838.K.P.w377051 G w079641) (w399838.K.P.w377051 G' w079641)
  refine (congrArg (w671894 _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, w066881, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (w841755.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 w894543).1
    obtain ⟨p1, p2⟩ := w523322 (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (w105584 n))
      (w203803 (w864450 (w926844 (((w841755.mem γ).1 g1).2 _ n.1) (w031811 x (S.C B.E) m0 w894543 (w105584 n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (w105584 n) _ m1).1 (w203803 (w864450 ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (w105584 n) _ w066881).1 (w203803 (w864450 ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, w485701⟩ := ((y.lp _ _ _ _ B.w938532).1 M δ₁ w894543).1 d1
    obtain ⟨N, hN⟩ := w995024 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (w343542 α *ᵥ v089970 δ₁ (w234091.v780494 B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (w343542 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [w234091.v747052.w196064 w485701, a3] at e1
    rw [w429480] at e2
    refine ⟨p, n, ?_, w864450 (w031811 x _ three_pos dvd_rfl (w105584 n) (w234091.w912113 w894543 d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = w482155 (w228282.v454453 𝒟.α u) w from funext e]
    exact w926844 (w225183 hN (w203803 p1)) (w864450 (w031811 x _ m0 w894543 n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨w228282.co M p.1, (S.C B.E).θ M (B.v687841 p), s • (S.C B.D).θ M p.2, ⟨_, w915989.w884074 ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, w105584 n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, w105584 n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (w429480 _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem w783540 (a : w481439) (x : w037870) (y : w281848) (l1 : w436873) (w113447 : w228282.w928204 8) (al : w740358.w809032 8)
    (fa : ∀ S, v116446 S → ∀ g M, w056784.v080436 8 g M → ∀ i : w529675 g M, Nonempty (w417289 S i)) :
    w948981 (fun F S => w019768 F ∧ w943260 F S) fun F S => w510712 F S ∧ w999565 F S := fun F S p h => by
  have w779923 := p.w779923.tow265480
  have L := w603348 a x y w113447 (fa S p.w596958) w779923 p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => w399838.K.P.w377051 (L g M lv i f R k) (w805401 w779923 (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : w056784.v080436 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.w596958 g M lv i
  obtain ⟨f, hf⟩ := w933047 w779923 p.nm a y y.conj l1 w399838.K.v783589.w397363 w113447 al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := w056784.w863139.w641148 lv k.1.1
  have l := (w576097 w779923 R).le
  have c : Fintype.card f.v657442.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (w399838.w693945.v665522 (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, w043570 lv, hM⟩).r) ((w599283 (by decide) _).trans (w779923.le _)))
  have u := w805401 w779923 (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, w802943 (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), w399838.K.P.w377051 ?_ (w805401 w779923 (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (w671894 _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (w623365 w779923 (b.trans (w805401 w779923 (m := 0) (by norm_num) R)) (c.trans (w805401 w779923 (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (w805401 w779923 (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem w769227 (a : w481439) (x : w037870) (y : w281848) (l1 : w436873) (w113447 : w228282.w928204 8) (al : w740358.w809032 8)
    (fa : ∀ S, v116446 S → ∀ g M, w056784.v080436 8 g M → ∀ i : w529675 g M, Nonempty (w417289 S i)) (pd : ∀ F, w265480 F → w019768 F) : w105489 :=
  fun F S p h => w783540 a x y l1 w113447 al fa F S p ⟨pd F p.w779923.tow265480, h⟩
end w837530.w740639
