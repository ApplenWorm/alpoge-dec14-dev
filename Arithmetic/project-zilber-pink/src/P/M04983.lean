import P.M83762

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.G
open w581521 w581521.v568754 w581521.w234091 w581521.w234091.w544874 Matrix Set w399838.U.w313887 w399838.K
open w299695 (w981314)
open w810138.F (v089376)
variable {D E : w063846} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem w766462 (dq : w810138.w527224.w721935) (lv : F.w249175) {S : w911996} (N : w451509 w042989 S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : w028215 e) (sd : w224615 D R)
    (w302158 : w224615 E R) (l : v080436 M R) (c : Countable K.toSubfield) (k : ∀ z, w123946 (w042989 R) z → z ∈ K) {x y} (z : w426023 e x y ∈ E.X)
    (u : w981314 D.X ((S.C D).θ M) K δ (w059429 (D.w499190 M) {x})) (w : w981314 D.X ((S.C D).θ M) K δ (w059429 (D.w499190 M) {y})) :
    w981314 E.X ((S.C E).θ M) K 1 (w059429 (E.w499190 M) {w426023 e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := w710101 (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := w133794 e s
    obtain ⟨a', b', rfl⟩ := w133794 e t
    rw [w936440 h, w243096, w243096, w243096]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := w133794 e s
    exact (w243096 a b).symm ▸ ((w719340 h a b).1 m).1) sd.1
  obtain ⟨β, w747348, w583709, w462446⟩ := w710101 (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := w133794 e s
    obtain ⟨a', b', rfl⟩ := w133794 e t
    rw [w936440 h, w878830, w878830, w878830]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := w133794 e s
    exact (w878830 a b).symm ▸ ((w719340 h a b).1 m).2) sd.1
  refine w347369 dq c (w641225 lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, w042049⟩ := w940667 (N.w779923 E D α 0 M M R w302158 sd l l a1 (fun _ => w037932 sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (w893910 lv g z)
  obtain ⟨q, ⟨-, w087246, w105579⟩, -, -, w358612⟩ := w940667 (N.w779923 E D β 0 M M R w302158 sd l l w747348 (fun _ => w037932 sd.1 (mul_zero (0 : ℝ))) w583709)
    (fun t o => f t (k t o)) (w893910 lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q w087246 p p1).1 (w864450 (w203803 w105579) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (w005403 h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, w399631, rfl⟩ := (w005403 h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := w133794 e q
  simp only [a3, w462446, w055416, w243096, w878830] at p1 w042049 w358612
  obtain ⟨s, s1, _, rfl, s2⟩ := w125472 u f ⟨_, g1, _, rfl, rfl⟩ ((w719340 h _ _).1 p1).1 w042049
  obtain ⟨t, t1, _, rfl, t2⟩ := w125472 w f ⟨_, g2, _, rfl, rfl⟩ ((w719340 h _ _).1 w087246).2 w358612
  exact ⟨_, m, ⟨_, (w005403 h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem w399631 t1, rfl⟩, _, rfl, by
    rw [w055416, w055416, s2, w963817, t2]⟩, p2⟩
theorem w370755 {n r : ℕ} {L : w148367 n} {J} {θ : Fin r → w196953 L J → ℂ} {ζ} (h : v827334 L J θ M R ζ) (l : R ≤ R') : v827334 L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, w117227 R P → w117227 R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem w963564 {F : ℕ → ℕ} (g : w265480 F) (h : ∀ R, w524132 R → F R ≤ ack 18 R) (s : ℕ) (b : w524132 (s + 65536)) : (w601798 g b).v836415 99 ≤ w927159 s := by
  have k : ∀ j, (w601798 g b).v836415 j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((w601798 g b).v639272 j).trans_le ((h _ ((w601798 g b).w774495 j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem w836759 (n1 : w810138.F.w966260) (w595371 : w810138.F.w738794) (dq : w810138.w527224.w721935) (lv : F.w249175) (w599009 : F.w997614) (w959335 : w288750) (w603763 : w812411) (fa : w640954) (fr : w846000)
    (ho : w444342) (al : w655437) (fl : w663842) (ms : w167898) (w341874 : w447751) (mv : G.w397094) {F : ℕ → ℕ} (g1 : w886645 F) (g2 : ∀ R, w524132 R → F R ≤ ack 18 R)
    (w457948 : w811516 w042989) (w253539 : w279962 F) (w279451 : w554734 F) (w222759 : w937554 F) : v227629 := fun n L J M s m w942729 M0 w654583 w618418 => by
  have g := g1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (w601798 g b).v836415 i := fun i => le_self_add.trans ((w601798 g b).up (Nat.zero_le i))
  have w710186 : ∀ i, v721114 L ((w601798 g b).v836415 i) := fun i => ⟨w942729.1.trans (o i), fun a j k => (w942729.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', w630743, w367541⟩ := w253539 n L _ b (w710186 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D ((w601798 g b).v836415 1) := ⟨(w601798 g b).w774495 1, w710186 1, w367541⟩
  obtain ⟨E, e, h, w302158⟩ := w108355 sd
  replace sd := w899648 sd ((w601798 g b).up (j := 2))
  replace w302158 := w899648 w302158 (o097893 (w601798 g b) _ 2)
  have l : v080436 M ((w601798 g b).v836415 2) := ⟨M0, w654583, w618418.trans (o 2)⟩
  obtain ⟨S, N, w597550⟩ := w801752 w457948
  obtain ⟨a, a1, r, θ, ζ, z, w097175, w731930⟩ := w222759 D _ M _ sd (w597550 D) l
  obtain ⟨c, k, x1, w838305, w862646⟩ := w279451 D _ M _ sd (w597550 D) l
  obtain ⟨c', k', w223984, y2, w501625⟩ := w279451 E _ M _ w302158 (w597550 E) l
  have w374330 := w963564 g g2 s b
  have up : w042989 ((w601798 g b).v836415 2) ≤ (w601798 g b).v836415 3 := (g1.w085608 _).trans ((w601798 g b).v639272 2).ge
  refine ⟨r, (mv _ _ J m _ w630743 M _ r θ ζ _ (w370755 w097175 (((w601798 g b).v639272 2).ge.trans ((w601798 g b).up.trans w374330)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := w832357 g b
  have : w219439 (w601798 g b) a 3 := ⟨a1.trans ((w601798 g b).v639272 2).ge⟩
  have : w219439 (w601798 g b) (A 1 ((w601798 g b).v836415 3)) 4 := ⟨w411932 g b 3 1 le_rfl⟩
  have w595379 : A 9 ((w601798 g b).v836415 2) ≤ (w601798 g b).v836415 30 := w411932 g b 2 28 le_rfl
  have d0 := (w134266 f).2
  have y : 3 ≤ w927159 s * d := le_trans (by decide) ((((w601798 g b).w774495 99).trans w374330).trans (Nat.le_mul_of_pos_right _ d0))
  have w130284 := fun p (v : Over D.L D.y₀ θ K p) => (w731930 K t 1 _).1 (w739797 lv fa ho w097175 v)
  have mt : ∀ p ∈ D.X, w610521 D.L D.y₀ (D.v804134 p) p := fun p u => ⟨⟨(L.w958473 u).2.1, u, (L.w958473 u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := w767269 n1 w595371 lv w959335 w603763 fr al ms l sd ((S.C D).base M M0 w654583).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (w130284 p v)
    replace j := w475849.mono j ((w596892 y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((w862646 _).trans ((o097893 (w601798 g b) _ 99).trans w374330))) k).trans
      (Nat.pow_le_pow_right (by omega) (w838305.trans (o097893 (w601798 g b) _ 30)))) w595379).trans
        (Nat.pow_le_pow_right (by omega) ((o097893 (w601798 g b) _ 99).trans w374330)))
    refine ⟨γ, i, {t | w684624 t ∈ D.v804134 (v089970 γ p) ∧ ∀ i, |t i| ≤ ((w927159 s * d) ^ w927159 s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (w610521 D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (w475849.v777704 j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (w893910 lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, w207706⟩ := w570714 fl ((w601798 g b).w774495 3) f
    have w097175 : ∀ {V}, w981314 D.X ((S.C D).θ M) K (a * 1) V → w981314 D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (w719340 h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := w767269 n1 w595371 lv w959335 w603763 fr al ms l w302158 ((S.C E).base M M0 w654583).1 w223984 f1 (w207706 _ (w802943 (N.nm E M _ w302158 l).ζ up))
      (w766462 dq lv N h sd w302158 l (w134266 f1).1 (fun t o => w207706 t (w802943 o up)) q (w097175 (w130284 p v)) (w097175 (w130284 _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (w005403 h lv w654583 γ).1 i
    refine (den lv w599009 w341874 h w302158 j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((w596892 y (w596892 y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (o097893 (w601798 g b) _ 30)))) w595379) w595379).trans
        (Nat.pow_le_pow_right (by omega) ((o097893 (w601798 g b) _ 99).trans w374330))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (w501625 1)).trans ((o097893 (w601798 g b) _ 99).trans w374330))
theorem top (n1 : w810138.F.w966260) (w595371 : w810138.F.w738794) (dq : w810138.w527224.w721935) (lv : F.w249175) (w599009 : F.w997614) (w959335 : w288750) (w603763 : w812411) (fa : w640954) (fr : w846000)
    (ho : w444342) (al : w655437) (fl : w663842) : w424917 := fun w798515 w676138 ms w341874 mv _ ok =>
  w836759 n1 w595371 dq lv w599009 w959335 w603763 fa fr ho al fl ms w341874 mv ok.w779923.1 ok.w779923.2 ok.w457948 ok.w253539 (w279451 w798515 w676138 ok)

end w399838.G
