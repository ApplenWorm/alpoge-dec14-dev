import P.M22570
import P.M66504
import P.M52667

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.U.w313887
open w581521 w581521.v568754 Matrix MvPolynomial w399838.K Set
open w299695 (w981314 w042895)
open w810138 (w478944)
open w810138.F (w357546 v089376)
variable {D E : w063846} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem w802943 {K : Type} [CommRing K] {z : K} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem w899648 (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => w802943 (h.2.2 i) l⟩
theorem w037932 {K : Type} [CommRing K] (b : w524132 R) {z : K} (h : z * z = z) : w123946 R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem w690568 (R : ℕ) : R ≤ w042989 R := (lt_ack_right _ R).le
theorem w592657 {α : Type} (z : w295602 E.n α) : (w283160 e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem w585753 {α : Type} (p : Fin j → w295602 D.n α) (i) : (fun a => w283160 e p (e (i, a))) = p i := funext fun a => by
  simp only [w283160, Equiv.symm_apply_apply]
variable (e) in
def v424999 (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem w975375 (h : w353565 e) (i) : w271790 E D (v424999 e i) 0 ∧ ∀ z, w343542 (v424999 e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, v424999 e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [v424999, mulVec, dotProduct]
  have k' : ∀ z, w343542 (v424999 e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [v424999, w343542, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((w592657 z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [w592657, w592657] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, w585753]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(v286093.w536226 (v929462 D)).2.1, zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]
theorem w249888 (w296653 : w879633) (w432980 : w280213) {S : w911996} (N : w451509 w042989 S) (h : w353565 e) (d : w224615 D R) (d' : w224615 E R) (w271445 : 0 < j) (l : j ≤ w042989 R) :
    w671894 (A 27 (w042989 R)) (w547025 E.X ((S.C E).θ 3) (v458770 e ((S.C D).θ 3))) := by
  have lv : v080436 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := w176093 (d.1.trans (w690568 R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) w296653 l fun i => N.w779923 E D (v424999 e i) 0 3 3 R d' d lv lv
      (fun a k => w037932 d.1 (by simp only [v424999, of_apply]; split_ifs <;> simp)) (fun _ => w037932 d.1 (mul_zero (0 : ℝ))) (w975375 h i).1
  simp only [(w975375 h _).2] at this
  refine (congrArg (w671894 _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((w592657 (y i)).symm ▸ m i)
  choose a a0 r using fun i => show w478944 ((S.C D).θ 3 fun a => y ⟨0, w271445⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, w271445⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, w271445⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, w271445⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((w432980 D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (w592657 _).symm, (w592657 _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, w271445⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, w271445⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, w271445⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, v458770, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem w411932 {F : ℕ → ℕ} (g : w265480 F) (b : w524132 R) (i n : ℕ) {k x : ℕ} (h : x ≤ (w601798 g b).v836415 i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (w601798 g b).v836415 (n + i) :=
  (w349825 g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem w531395 {F : ℕ → ℕ} (g : w265480 F) (b : w524132 R) (k x i j : ℕ) [w219439 (w601798 g b) k i] [w219439 (w601798 g b) x j] :
    w219439 (w601798 g b) (w731930 k x) (1 + (max j i + 1)) :=
  ⟨(w301140 k x).trans ((ack_le_ack (by omega) le_rfl).trans (w411932 g b _ 1 (k := 1) (o097893 _ _ _ le_rfl)))⟩
theorem w832357 {F : ℕ → ℕ} (g : w265480 F) (b : w524132 R) (n x i : ℕ) [w219439 (w601798 g b) x i] : w219439 (w601798 g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (o097893 (w601798 g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def w554734 (F : ℕ → ℕ) : Prop := w189009 fun D C M R => ∃ c k, w399838.F.w617510 D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem w279451 (w798515 : w399838.F.w007567) (w676138 : w399838.F.w662694) {F : ℕ → ℕ} (ok : w290201 F) : w554734 F := fun D C M R sd w597550 l => by
  obtain ⟨S, N, rfl, -⟩ := w597550.v956908 w597550
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.w779923.1.tow265480
  refine ⟨_, _, w676138 D M _ _ _ l.1 l.2.1 B _ _ _ al (w798515 S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.w996675 D _ M R sd w597550 l) (ok.w040329 D _ M R sd w597550 l) (le_trans (by decide) ((w601798 g sd.1).w774495 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.w779923.1.w085608 R))), ?_, fun δ => ?_⟩
  · have : w219439 (w601798 g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact o097893 (w601798 g sd.1) _ 9
  · have b : w524132 (δ + R) := sd.1.trans le_add_self
    have : w219439 (w601798 g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : w219439 (w601798 g b) δ 0 := ⟨le_self_add⟩
    have : w219439 (w601798 g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := w531395 g b
    simp only [v778588]
    exact o097893 (w601798 g b) _ 19

theorem w279399 (fx : w299695.w409063) (dq : w810138.w527224.w721935) (lv : F.w249175) (w959335 : w288750) (w603763 : w812411) (fr : w846000) (w001567 : w660895) (w296653 : w879633) (fl : w663842)
    (w857491 : w101355) (w432980 : w280213) (par : w499655) (key : w369628) {F : ℕ → ℕ} (g1 : w886645 F) (w279451 : w554734 F) (D : w063846) (C : D.v410370) (R : ℕ) (sd : w224615 D R)
    (w597550 : w102596 C) : w387379 D (C.θ 3) fun d => w733626 F (d + R) := fun d V v dg => by
  classical
  obtain ⟨w457948, rfl⟩ := w597550
  have N := w457948.choose_spec
  have w597550 : ∀ E, w102596 (w457948.choose.C E) := fun E => ⟨w457948, rfl⟩
  generalize w457948.choose = S at *
  have g := g1.tow265480
  have b : w524132 (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (w601798 g b).v836415 i → w042989 x ≤ (w601798 g b).v836415 (i + 1) := fun i x l =>
    (g1.w085608 x).trans ((g.mono l).trans ((w601798 g b).v639272 i).ge)
  have w166225 : ∀ i, v080436 3 ((w601798 g b).v836415 i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((w601798 g b).w774495 i)⟩
  have : w219439 (w601798 g b) d 0 := ⟨le_self_add⟩
  have : w219439 (w601798 g b) R 0 := ⟨le_add_self⟩
  have : w219439 (w601798 g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : w219439 (w601798 g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (w899648 sd le_add_self) (w166225 0)).r.trans (up 0 le_rfl)⟩
  have := w832357 g b
  obtain ⟨j, hj⟩ : ∃ j, j = v665522 (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : w219439 (w601798 g b) j 8 := ⟨by rw [hj, v665522]; exact o097893 _ _ _⟩
  obtain ⟨E, e, h, w302158⟩ := w857491 D j
  replace w302158 := w899648 (w302158 _ (w899648 sd (o097893 (w601798 g b) R 8)) (o097893 _ _ _)) (o097893 (w601798 g b) _ 9)
  have ne := N.nm E 3 _ w302158 (w166225 9)
  have : w219439 (w601798 g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → w671894 ((w601798 g b).v836415 i) (w547025 E.X ((S.C E).θ 3) (v458770 e ((S.C D).θ 3))) := fun i l => P.w377051
    (w249888 w296653 w432980 N h (w899648 sd (o097893 _ _ _)) w302158 (by omega) ((o097893 (w601798 g b) j 9).trans (w690568 _)))
      ((w411932 g b 10 3 (up 9 le_rfl)).trans ((w601798 g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := w432980 D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (w959335 E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have w694113 : E.w499190 3 ≤ E.w499190 1 := fun _ u => w648609 lv (v905798 lv u)
  have c2 : v556251 E.L E.y₀ (E.w499190 3) = w810138.F.v556251 E.X (w357546 (v458770 e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ w694113 W).trans (((w603763 E _ w694113).2.1 W).trans (cl W)))
  choose P k p0 w456038 w475049 p1 p2 using par (Fin ((S.C D).r 3)) (w293545 D ((S.C D).θ 3) V) d j _ ((w601798 g b).w774495 8) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _)
  have w617143 : w981314 E.X (v458770 e ((S.C D).θ 3)) univ ((w601798 g b).v836415 15) {z ∈ E.X | ∀ c, eval (v458770 e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (w456038 c).trans (w411932 g b 10 5 (o097893 _ _ _)),
      (w475049 c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, w207706⟩ := w801345 fl ((w601798 g b).w774495 14)
  have w020316 := w347369 dq f2 (w033404 ((w601798 g b).w774495 15) (o097893 _ _ _) (o097893 _ _ _) w001567 w296653 (w399838.K.P.w377051 (w703673 ((w601798 g b).w774495 14) (o097893 _ _ _)
    (o097893 _ _ _) (G 14 le_rfl)) (w411932 g b 14 1 le_rfl)) w617143 ((c1 _).2 (w666083 w617143).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := w940667 (G 14 le_rfl) (fun z w => f z (w207706 z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (w207706 z (w802943 w (w411932 g b 9 5 (o097893 _ _ _))))) n)] at this
    rw [o]
    exact (w615984 (w475049 c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, w279451, -, w838305⟩ := w279451 E _ 3 _ w302158 (w597550 E) (w166225 9)
  obtain ⟨w247127, ω, w187560, w850106, w392929⟩ := (w279451 _ le_rfl w694113 _ (c2 ▸ (w666083 w617143).1)).2 _ _ 1 K one_pos f1
    (w207706 _ (w802943 ne.ζ ((up 9 le_rfl).trans (w601798 g b).up))) w020316
  have : w219439 (w601798 g b) (A 27 ((w601798 g b).v836415 15)) 18 := ⟨w411932 g b 15 3 le_rfl⟩
  have : w219439 (w601798 g b) (A 1 ((w601798 g b).v836415 14)) 15 := ⟨w411932 g b 14 1 le_rfl⟩
  have : w219439 (w601798 g b) (A 27 ((w601798 g b).v836415 40)) 43 := ⟨w411932 g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at w187560
  replace w187560 := w187560.trans ((Nat.mul_le_mul_right _ (w838305 _)).trans (o097893 (w601798 g b) _ 40))
  unfold v005280 w061664 w316019 dim v043199 w989219 at w392929
  unfold w061664 w316019 dim v043199 w989219 at w247127 w850106
  rw [c2] at w247127 w850106 w392929
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((w601798 g b).v836415 55) V _ ((w601798 g b).w774495 55) (o097893 _ _ _) (hj ▸ Nat.lt_succ_self _) v (w666083 w617143).1
    (fun q u => ⟨(h.2.1 q).2 fun i => v805736.w446365.w253824 v.1 (u i), fun c => by
      simpa only [v458770, w585753, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => w399838.F.w610785 ⟨fx.w464591, fx.w948529, fx.w294458, fx.w227671, fx.w177008, fx.w602140, fx.w398042, fx.w508321, fx.w913482, fx.w649489, fx.w067705⟩ m w
      fun c => ⟨P c, k c, p0 c, w475049 c, fun y u => (l u).2 c⟩)
    ⟨w247127, Nat.cast_le.2 (w850106.trans (w187560.trans (w601798 g b).up)), fun W w c => by
      obtain ⟨⟨Z, w223984, y2⟩, -⟩ := w392929 W w
      obtain ⟨Q, q⟩ := (w056784.A.w956071 fx m (δ := (w601798 g b).v836415 45) (w228561 ((w601798 g b).w774495 15) (o097893 _ _ _) (o097893 _ _ _) w001567 w296653 (G 15 (by omega)) m)
        (o097893 _ _ _) (o097893 _ _ _) (w056784.A.w281881 (w033404 ((w601798 g b).w774495 40) (o097893 _ _ _) (o097893 _ _ _) w001567 w296653 (G 40 (by omega))
          (w056784.A.w281881 (w666083 w223984).2 w187560) ((c1 Z).1 (w666083 w223984).1)) (o097893 _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [w056784.A.w219224]; exact o097893 _ _ _), q⟩⟩
  exact ⟨Θ, w724932 t1 (w411932 g b 55 44 le_rfl), t2⟩
theorem w346712 (fx : w299695.w409063) (dq : w810138.w527224.w721935) (lv : F.w249175) (w959335 : w288750) (w603763 : w812411) (fr : w846000) (w001567 : w660895) (w296653 : w879633) (fl : w663842) :
    w438378 := fun w857491 w432980 par key w798515 w676138 _ ok => w279399 fx dq lv w959335 w603763 fr w001567 w296653 fl w857491 w432980 (w481178 par) key ok.w779923.1 (w279451 w798515 w676138 ok)

end w399838.U.w313887
