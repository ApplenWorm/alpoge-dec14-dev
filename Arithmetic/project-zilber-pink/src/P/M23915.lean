import P.M42450
import P.M22555
import P.M39759
import P.M01698
import P.M07028
import P.M28264
import P.M67588
import P.M72322

set_option autoImplicit false
noncomputable section
namespace w837530.w945636
open Matrix w581521 w175273 Set MvPolynomial
open w175273.w892357 (w668408 w496948 v460018 w060384 w228768 w632472)
open w228282.v542856 (w042137 w858241 w185545 w756166)
open w299695 (w981314 w042895 E w633640)
open w056784.A (w145985 w281881 w219224)
open w810138.F (w357546)
open w399838.K (w601798 o097893 w219439)

theorem w812760 {n δ δ' : ℕ} {D : w194980 n} {μ₀ Γ V} (h : v468098 D μ₀ Γ δ V) (l : δ ≤ δ') : v468098 D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem w208995 (a : w481439) (x : w037870) (fx : w299695.w409063) (w321856 : w964983.v715206.w546966) (l1 : w436873) (w377185 : w390190) (w921768 : w860035) (w741975 : w232756)
    (fa : ∀ S, w581521.v116446 S → w740358.w350316 9 S) (w085240 : w399838.K.w061500) (li : w399838.B.w013658) (w942729 : w399838.w651187.w349564)
    (fst : v821721.w097783) (sr : v821721.w097933) (w823946 : v821721.w026459) (w426179 : v821721.w848704) (sep : v821721.w973852) : w533422 := by
  rintro F S w322294 ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ w302158 lv w566685 gp δ
  have G := w322294.w779923.tow265480
  have w595790 : 65536 ≤ R := w302158.2.2.1.1.1
  have w894543 := w740358.v395425 lv
  have w180261 : w056784.v080436 7 g M := lv.mono (by norm_num) le_rfl
  have w925231 := ((S.C B.D).base M lv.1 w894543).1
  have lm := w921768 g M w180261 r B _ _ _ w925231
  obtain ⟨s0, mp, -⟩ := w741975 n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, w085098, go⟩, -⟩, ⟨𝒯, w457948⟩, par, -⟩ := lm
  obtain ⟨w962180, ⟨k, kl, bs⟩, -⟩ := w322294.nm.nm B.D M R w302158.2.2.1.1 ⟨lv.1, w894543, w566685⟩
  have r1 := (w576097 G R).le
  have r2 := w633640 1 (F R)
  have w785716 : w056784.w863139 g r M (F R) := ⟨(w299695.w689939 95 w566685).trans (w029068 G (m := 0) w595790 le_rfl), w302158.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv w785716
  have w080042 : E 3 R ≤ E 1 (F R) := (w029068 G (m := 0) w595790 le_rfl).trans r2
  have w292559 : Fintype.card (w228282.w247873 g r M) ≤ E 1 (F R) := (w056784.v542856.w392839 (δ := 0) (w595790.trans r1) (Nat.le_of_add_right_le w785716.2)
    (Nat.le_of_add_left_le w785716.2) (w566685.trans r1) (Nat.zero_le _) (w056784.v542856.w873003 g r M)).1
  have w279451 : w399838.w524132 (δ + R) := le_add_left w595790
  have n1 : w219439 (w601798 G w279451) (F R) 1 := ⟨G.mono le_add_self⟩
  have w570428 : w219439 (w601798 G w279451) (E 1 (F R)) 2 := ⟨w029068 G (m := 1) (w595790.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs w080042 w292559 w570428
  have w128421 : 65536 ≤ b := w595790.trans (r1.trans r2)
  obtain ⟨t1, t2, w823203, w748634⟩ := sr n D μ₀ p g r B 𝔲 e R w302158
  have w582664 : v821721.w413510 e b := ⟨t1.trans w080042, t2.trans w080042, fun i u v => w399838.B.w942054 (w823203 i u v) w080042, fun t u A w160042 h i =>
    (w748634 t u A w160042 h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w080042) w160042)⟩
  have sc := v762676 (b := b) x w321856 lv.1 w894543 (by omega) bs
  have lw : v821721.Lw e M (B.D.w499190 M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace w823946 := w823946 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ w128421 al (by omega) (kl.trans r2) w582664 fs sc lw δ
  replace w426179 := w426179 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ w128421 al (by omega) (kl.trans r2) w582664 fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : w219439 (w601798 G w279451) δ 0 := ⟨le_self_add⟩
  have w074350 : ∀ j ≤ 999, E j (δ + b) ≤ (w601798 G w279451).v836415 4 := fun j l => w029068 G (m := 3) (le_add_left w128421) (o097893 (w601798 G w279451) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine w812760 (δ := E 2 (δ + b)) (w185545 (X := w175273.v202846 D.v906890 μ₀) (𝓕 := w281062 D.v906890 μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((w074350 2 (by norm_num)).trans ((w601798 G w279451).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (w756166 (X := w175273.v202846 D.v906890 μ₀) (𝓕 := w281062 D.v906890 μ₀ Γ _) (w823946 P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨w763775, hM⟩, -⟩ := a.b.w409611 g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := w056784.v542856.w775107 a.l.w556812 (a.b.w860498 g r M _ _ go) hM
  obtain ⟨f⟩ := fa S w322294.w596958 g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M w180261 _ f b ⟨⟨⟨w785716.1.trans r2, w785716.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le w292559,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, w837530.w128656 w302158.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.v657442.θ z i = w228768 (w228282.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, w060384 M ⊥ Z → w632472 M Z N → w056784.w992178 (w228768 (w228282.co M) ((S.C B.D).θ M)) (w810138.F.dim (B.X r)
      (w357546 (w228768 (w228282.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := w228282.w018871.w886097 _ hq ((g2 N).2 Z u v)
    rwa [show f.v657442.w293545 Z = _ from congrArg (w810138.F.dim (B.X r) · Z) (w228282.w018871.w122194 _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (w377185 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (w736679.w504903.ge (mem_connectedComponentIn p))
  rw [w736679.w504903] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have w392112 := w302158.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := w942729 B.E R w595790 ⟨w392112.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (w392112.2.1.2 i j k))⟩
  obtain ⟨N, w966260, N2⟩ := (hc _ _ (w402292 a w085240 li w302158)).1 _ no.2
  have : w219439 (w601798 G w279451) R 0 := ⟨le_add_self⟩
  have : w219439 (w601798 G w279451) (E 4 R) 1 := ⟨w029068 G (m := 0) w595790 le_add_self⟩
  have : w219439 (w601798 G w279451) c 4 := ⟨cl.trans ((w399838.K.w349825 G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : w219439 (w601798 G w279451) (F b) 3 := ⟨w922984 G (m := 2) w570428.le⟩
  have : w219439 (w601798 G w279451) (Fintype.card (w228282.w247873 g r M)) 2 := ⟨w292559.trans w570428.le⟩
  have : w219439 (w601798 G w279451) ((S.C B.D).r M) 1 := ⟨w962180.trans n1.le⟩
  have : w219439 (w601798 G w279451) (w219224 (Fintype.card (w228282.w247873 g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [w219224]; exact o097893 _ _ _⟩
  have w785121 : w060384 M ⊥ (w892357.w059429 M (v460018 (e.w573261 ⊤) (e.σ μ₀))) := ⟨_, _, ad, w736679.w163321 _, rfl⟩
  have w484984 := s0.1 _ w785121
  have w333408 := w281881 (w145985 fx w457948 w484984 (o097893 (w601798 G w279451) _ 9) (w056784.A.w992178.mono (deg _ ((w601798 G w279451).v836415 6) w785121
    ⟨_, _, ad, ⟨w173465 w085240 w302158 (o097893 _ _ _), N, w966260.trans (o097893 _ _ _), N2⟩, rfl⟩) (o097893 _ _ _))) (o097893 (w601798 G w279451) _ 11)
  have pr : ∀ Y ⊆ v460018 (e.w573261 ⊤) (e.σ μ₀), ∀ z ∈ w892357.w059429 M Y, ∃ y ∈ Y, w810138.w478944 (w228768 (w228282.co M) ((S.C B.D).θ M) y)
      (w228768 (w228282.co M) ((S.C B.D).θ M) z) ∧ z ∈ w892357.w059429 M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := w175273.w568053 a (fun _ m => w042137 w484984.1 (w175273.w884074 (s m))) u
    exact ⟨y, i, (par _ (w042137 w484984.1 (w175273.w884074 (s i))) _ (w042137 w484984.1 (w175273.w253176 s u))).2 j, j⟩
  have fb := v892529 fx w457948 (s0.1 _ f.spec.top) (o097893 (w601798 G w279451) _ 9) (w056784.A.w992178.mono (deg _ _ f.spec.top g1) (o097893 _ _ _)) w333408 (o097893 _ _ _) (o097893 _ _ _)
    (fun _ => w175273.w884074) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have w985925 : V ⊆ w175273.v202846 D μ₀ := w042137 (w736679.w672707 (D := D.v906890) v)
  have sV : e.σ '' V ⊆ v460018 (e.w573261 ⊤) (e.σ μ₀) := (image_mono w985925).trans w.ge
  refine w425964 ((w175273.w253176 sV).trans (w042137 w484984.1)) fun z u m => ?_
  by_cases o : z ∈ w892357.w059429 M (v460018 (e.w573261 ⊤) (e.σ μ₀))
  · obtain ⟨y, w223984, y2, w501625⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le w223984
    obtain ⟨φ, f1, f2, w207706⟩ := w756166 (X := w175273.v202846 D.v906890 μ₀) (𝓕 := w281062 D.v906890 μ₀ Γ δ) v i fun j =>
      m (w175273.w253176 (singleton_subset_iff.2 (mem_image_of_mem _ j)) w501625)
    obtain ⟨j, t, w271445, w560522, w464246, hb, t0, w317680⟩ := w426179 φ f1 μ i w207706
    rw [← w] at w464246 hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, w042049⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 w894543 go w925231 w457948 no w484984 fb w271445 w464246 hb _ w223984 t0
    have : w219439 (w601798 G w279451) j 4 := ⟨w560522.trans (w074350 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (o097893 (w601798 G w279451) _ 99), hd⟩, p1⟩, mt (w858241 ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, w822701, -⟩ := pr _ sV z' u'
    exact (w858241 ⟨d, P, hd, p1, rfl⟩ w822701).2 (w042049 _ (sV (mem_image_of_mem _ i')) (w317680 μ' (w985925 i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := w281881 w333408 ((w601798 G w279451).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (w175273.w253176 sV u')).2 P i⟩
end w837530.w945636
