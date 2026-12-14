import P.M52160
import P.M63123
import P.M13139
import P.M94434

set_option autoImplicit false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F
open w228282 (v482476 w419489)
open w228282.N (w368519)
open w399838 (w224615 w524132)
open w399838.K (w601798 o097893)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem w203318 {K : Type} [CommRing K] {z : K} (h : w399838.w123946 R z) (l : R ≤ R') : w399838.w123946 R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem w892406 {D : w063846} (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => w203318 (h.2.2 j) l⟩
theorem w263076 {D : w063846} (h : w224615 D R) : w399838.w693945.w117227 D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem w144753 {g : ℕ} {B : w892357 g} (h : w837530.w753068 B R) (l : R ≤ R') : w837530.w753068 B R' :=
  ⟨w892406 h.1 l, w892406 h.2.1 l, w892406 h.2.2.1 l, fun i j k => w203318 (h.2.2.2 i j k) l⟩
theorem w042172 {g M : ℕ} {ι : w529675 g M} (h : w837530.w863139 ι R) (l : R ≤ R') : w837530.w863139 ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, w144753 h.2 l⟩
theorem w298926 {D : w063846} {y} (h : w399838.w583508 D R y) (p : 0 < R) (l : R ≤ R') : w399838.w583508 D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    w399838.w463310.w272269 u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem w990517 (a : w481439) (x₀ : w037870) (y₀ : w281848) (w749342 : w432984) (l1 : w436873) (w079641 : w968803) (w166225 : w093973) (two : w616915) (w092225 : w964983.w388141) (w057762 : w810138.N.w679189)
    {w568087 : ℕ} (hκ : w568087 ≤ 7) (w113447 : w228282.w928204 w568087) (w097175 : w740358.w282578 w568087) (w914363 : w740358.w918180 w568087) (al : w740358.w809032 w568087) (ju : w740358.w512508 w568087) : w837530.w733389 := by
  rintro Φ 𝒮 w322294 ⟨pd, w731930, cn, w909882⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R w785716
  have w265582 : w056784.v080436 w568087 g M := lv.mono hκ le_rfl
  have w568345 : w056784.v080436 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (w299695.w633640 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := w113447 g M w265582
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.w441847.2.1
  have w537118 : w837530.w753068 B R := w785716.2
  have w202300 : M ≤ R := (w299695.w633640 95 M).trans w785716.1.1.1
  have w779923 : g + r ≤ R := w785716.1.1.2
  obtain ⟨𝔰, s0, s1, s2, w624511⟩ : ∃ 𝔰 : w399838.K.Sc, R = 𝔰.v836415 0 ∧ (∀ j, Φ (𝔰.v836415 j) = 𝔰.v836415 (j + 1)) ∧ (∀ j, w399838.A 30 (𝔰.v836415 j) ≤ 𝔰.v836415 (4 + j)) ∧
      𝔰.v836415 99 = w399838.w733626 Φ R := ⟨w601798 w322294.w779923.tow265480 w537118.1.1, rfl, fun j => ((w601798 w322294.w779923.tow265480 w537118.1.1).v639272 j).symm, fun j =>
    (w399838.K.w349825 w322294.w779923.tow265480 (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → w399838.K.w219439 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.v836415 j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨w674330, w399631, w514551, w532452, w760360⟩ := And.intro (i le_rfl) (And.intro (i w202300) (And.intro (i (le_self_add.trans w779923))
    (And.intro (i (le_add_self.trans w779923)) (i w537118.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (w322294.nm.nm B.D M R w537118.1 ⟨M0, h3, w202300⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := w322294.red B.D _ (w892406 w537118.1 (up 0))
  replace r2 := (r2 M M0 (w202300.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w661631 (𝔰.v836415 20) (v481252 γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := w228282.w556393.w709523 a.G.f.w586532 a.l.w057649 a.l.w051665 a.l.w176739 w057762 h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, w298926 w (M0.trans_le (w202300.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, w752123, hΓ⟩ := (w228282.w334846.v627290 a.G a.l a.b).w601882 (g := g) (r := r) M0 h2
  obtain ⟨T, w908345, hT⟩ := w399838.w463310.w414867 B.D.n (𝔰.v836415 (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, w399838.K.w219439 𝔰 x 2 ∧ Fintype.card (w810138.w529675 g M) = x := ⟨M ^ (g + g), ⟨o097893 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, w445233⟩ : ∃ x, w399838.K.w219439 𝔰 x 2 ∧ Fintype.card (w228282.w570889 r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (o097893 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace w752123 : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← w445233, ← Fintype.card_prod]; exact w752123
  have w852352 : w399838.K.w219439 𝔰 Γ.card 9 := ⟨w752123.trans (o097893 𝔰 _ _)⟩
  have w771264 : w399838.K.w219439 𝔰 T.card 9 := ⟨w908345.trans (o097893 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (w228282.w570889 r → w810138.w529675 g M) * 𝔰.v836415 (20 + 1) * 3 ≤ w399838.w733626 Φ R := by
    rw [Fintype.card_fun (α := w228282.w570889 r), ex, w445233]
    exact (o097893 𝔰 _ 99).trans_eq w624511
  have L := (l1 g r B).2
  have w504903 := fun V (cut : w299695.w981314 (B.X r) (w228768 D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => w110880 (S := S) (Q := Q) (C := 𝔰.v836415 (20 + 1))
    a x₀ w749342 l1 h3 hg D M0 (w097175 g M w265582 r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M w265582 r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (w914363 g M w265582 r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M w265582 r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (w912113 x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (w912113 x₀.lv _ h3 w)), w⟩) nu (cut.v417229 subset_rfl)
    (w410458 a x₀ w749342 l1 w092225 M0 h2 (a.b.w860498 g r M _ _ hg) D bs w785716.1.2.2.1 cut (o097893 𝔰 _ _) (o097893 𝔰 _ _))
  rw [← s1 20] at w504903
  refine ⟨fun e V e0 w316332 cut k N F n1 hF => ?_, fun e V e0 w316332 cut s hs k N F n1 hF => ?_⟩
  · have hV : v556251 (B.X r) (w357546 (w228768 D.θ ((𝒮.C B.D).θ M))) V := cut.v417229 subset_rfl
    have w743392 := i w316332
    refine w504903 V cut _ _ (w350398 a l1 cn w568345 φ (w042172 w785716 (up 20))) 0 e0 (o097893 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, w490815⟩ := hF p m
    obtain ⟨w617143, w020316, -⟩ := w396265 a l1 D.symm (w368519 hV v) u
    change v657442 M 𝔲 p = w059429 M (v460018 (B := B) (r := r) l x) at w490815
    rw [v657442, ← w020316] at w490815
    obtain ⟨γ₀, g1, δ₀, g2, w, w731638, w969539⟩ := w490815.le (w884074 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z w617143).1).1).1)
    obtain ⟨w247127, w187560, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w w731638
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((w749342 g r B).1 γ₀ (w228282.w822929 a.l g1) δ₀ (w912113 x₀.lv _ h3 g2)) ((w749342 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, w823203, w748634⟩ := t' l'
    obtain ⟨w874698, w673434, w105799, -⟩ := t2 w w247127
    rw [← show z = v481252 γ₀ δ₀ w from w969539] at w874698 w673434 w105799
    obtain ⟨-, t8, t9, -⟩ := w748634 z w874698
    refine ⟨l'', t8 (w673434 ((((L _ _).1 v2).2 w).1 w731638)), w813017 (w823203 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (v892529 a x₀ w749342 l1 h3 w079641 w166225 D.symm w874698 (w105799.ge.trans ?_))).trans (w031880 w749342 l1 D.symm i d w617143).2.1.le)⟩
    rintro _ ⟨o, w802905, rfl⟩
    exact w490815.ge ⟨γ₀, g1, δ₀, g2, o, w187560.le w802905, rfl⟩
  have hV : v556251 (B.X r) (w357546 (w228768 D.θ ((𝒮.C B.D).θ M))) V := cut.v417229 subset_rfl
  have w743392 := i w316332
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (w892406 w537118.1 (up 0)) (w892406 w537118.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (w892406 w537118.2.2.1 (up 0)) (w892406 w537118.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, w451989⟩ := w322294.w678970 (g + g) D₂ _ (o097893 𝔰 _ _) d₂
  have w742736 := w888401 (w322294.red B.E _ (w892406 w537118.2.2.1 (up 0))).1 (w322294.red B.E _ (w892406 w537118.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at w451989 w742736
  rw [s1] at w742736
  obtain ⟨⟨a₁, w630743, w456038⟩, a₂, w367541, w475049⟩ := And.intro (w234091.w475849.w409511 B.E _ (𝔰.w774495 0) (w263076 (w892406 w537118.2.2.1 (up 0)))) (w234091.w475849.w409511 E₂ _ d₃.1 (w263076 d₃))
  obtain ⟨c, w030712, w303567⟩ := w123457 𝔰 q₂ x₀ w742736 w456038 w475049 ⟨𝔰.up⟩ ⟨(w630743.trans (s2 _)).trans 𝔰.up⟩ ⟨(w367541.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, w437510, w011662⟩ := w058950 𝔰 a l1 D.symm x₀ w749342 q w303567 (w731930 g r B B B₂ e₁ E₂ e₂ _ q q₂ (o097893 𝔰 _ _) (w144753 w537118 (up _)) (w144753 w537118 (up _)) w451989
    (w892406 d₃ 𝔰.up)) w785716.1.2.2.2 w030712 ⟨(s1 _).le⟩ w674330
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine w504903 V cut _ _ (w620071 a l1 y₀ two w909882 w568345 φ (w042172 w785716 (up 20)) q (w144753 w451989 𝔰.up)) n e0 (o097893 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, w490815, w269817, v6, w623771⟩ := hF p m
  exact (w011662 _ s hs p (w368519 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, w490815, w269817, Nat.cast_le.2 (Nat.le_floor v6), w623771⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, w813017 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end w175273.J
