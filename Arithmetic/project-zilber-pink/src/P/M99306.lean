import P.M36625
import P.M44305
import P.M75109
import P.M72383
import P.M53724

set_option autoImplicit false
noncomputable section
namespace w837530.w767639
open w581521 w581521.L Matrix Module w175273 w228282 w810138 w228282.w556393
open w299695 (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w167569 {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : w591806 𝔫.toSubmodule X) (h' : w591806 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    w591806 (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, w747348, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', w583709, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n w583709) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n w747348) a' a2)) (𝔨.lie_mem w747348 w583709) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, w378386.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, w378386.mono k.2 (Nat.le_add_left _ _)⟩
theorem w112504 (a : w481439) (l1 : w810138.v804937) (w079641 : w810138.v972529) (w924829 : w810138.w311857) (w617143 : w810138.v532899) (w209388 : w810138.w831177) {F : ℕ → ℕ} (w779923 : w399838.w265480 F) : w143659 F := by
  rintro g r N hB hg 𝔮 𝔫 w271382 𝔲 w200115 T T' w419095 w877816 s u w564880 n w w929072 w113447 sz ⟨𝔨, w456038, w475049, w303567, w824431⟩
  replace hB : w299695.w524132 N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := w580425.w228190 g N hB (by omega)
  obtain ⟨d1, -, -, -, w531433, w644158⟩ : w688233 g r (E 10 N) := w141596 hB (by omega) (by omega) (w299695.w848451 (by decide) _)
  obtain ⟨f, pf, hN⟩ := w488604 w079641 a.l.w057649 a.l.w051665 a.l.w751528 a.l.w207139 a.l.w717386 g r _ d1 (w668472 l1 w079641 w924829 w617143 w209388 a.l.w057649 a.l.w051665 a.l.w176739 a.l.w751528
    a.l.w556812 a.l.w207139 a.l.w717386 g r c0 _ (hB.E 1) (w299695.w718892 1 (by omega)) (w299695.w718892 1 (by omega)) c1 (E 10 N) (w299695.w579519 9 1 N).le)
  obtain ⟨fn, w153357, hn⟩ := w902565 (w613553 (g + r)) _ w531433 w644158
  have K := w697355 _ _ w644158
  have b := (w299695.v791119 hB ((v921748.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (w153357.comp pf))))).val (.v570375 (w299695.w633640 10 N))).mono).trans
    ((w978724 (by omega) (by omega)).trans ((w599283 (m := 1) (by omega) N).trans (w779923.le N)))
  have w973823 := a.l.w077218 g r
  have w311857 := (a.l.w556812 g r).2.2
  obtain ⟨n', w247127, w187560⟩ := (w973823 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.w176739 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := w208700 a.l i
  have back : ∀ 𝔩, w228282.w496948 𝔩 T' → w117227 𝔩 N → ∃ w075773 : Lie (g + r), w591806 w075773.toSubmodule (f N) ∧ ∃ w575188, w773707 (v886128 γ⁻¹.1) w075773 w575188 ∧ w228282.w496948 w075773 (w810138.v089970 γ.1 T') ∧
      w228282.v460018 w075773 (w810138.v089970 γ.1 T') = w810138.v089970 γ.1 '' w228282.v460018 𝔩 T' ∧ ∀ 𝔲, v482476 g 𝔲 ≤ 𝔩 → v482476 g 𝔲 ≤ w075773 := fun 𝔩 h z => by
    obtain ⟨w431854, c1⟩ := w648601 a.G γ 𝔩
    obtain ⟨t1, t2, w823203⟩ := w120770 a.G a.l i c1
    obtain ⟨w075773, m, -, x1, w838305, w862646⟩ := (hN _ _ _ hr (t1 _ z) ((w823203 T' w.1).1 h)).2
    exact ⟨w075773, m, _, (w648601 a.G γ⁻¹ w075773).choose_spec, x1, w838305.trans (w823203 T' w.1).2.2.1.symm, fun 𝔲 e => w862646 𝔲 (t2 𝔲 e)⟩
  obtain ⟨w139789, m1, -, -, x1, w838305, w862646⟩ := back 𝔫 n' sz
  obtain ⟨w132848, w066881, -, -, w223984, y2, -⟩ := back 𝔨 w456038 w824431
  have u1 : v482476 g w200115 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (w311857 T n.1).2.2.2.2.2 𝔲 w419095 |>.1
  have am' := am.w784722.1 (w113447 w)
  have w965897 := ((w973823 _ T (am.w831843 a.l)).2.1 T' (w113447 w)).2.1
  have km : w228282.v460018 𝔨 T' ⊆ w228282.v460018 (w240665 𝔲 T) T' := w475049.trans (by
    rw [w240665, sup_comm]
    exact w439676 a ((w311857 T' w.1).2.2.2.2.2 w200115 w877816).2.1 ((w311857 T' w.1).1.w831843 a.l) (w182339 a.l w200115 (w311857 T' w.1).1.2.1) (am'.w831843 a.l)
      ((w208748 u1 _).trans (by rw [w247127, w965897]; exact w113447)) (w208748 (am'.w731507 a.l) _))
  have w183657 : w228282.w496948 (w132848 ⊓ w139789.normalizer) (w810138.v089970 γ.1 T') ∧ w228282.v460018 w132848 (w810138.v089970 γ.1 T') ⊆ w228282.v460018 (w132848 ⊓ w139789.normalizer) (w810138.v089970 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
    have ap := (p2 _ x1.1).1.w682124 a.l x1
    obtain ⟨e1, e2, -⟩ := (w973823 w132848 _ w223984).2.2.2.1 _ (ap.w831843 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show w132848 ≤ 𝔭 from fun A h => (p1 A).2 (w223984.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono w475049).trans (((w120770 a.G a.l i (w905032 a.G a.l i w200115 w.1)).2.2 T' w.1).2.2.1.le.trans (w208748 (sup_le (ap.w731507 a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (w862646 _ u1 h))) ((w862646 _ u1).trans w139789.le_normalizer)
  have w131407 := (((w973823 w139789 _ x1).2.2.2.1 _ w183657.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := w648601 a.G γ⁻¹ (w139789 ⊔ w132848 ⊓ w139789.normalizer)
  obtain ⟨t1, t2, w823203⟩ := w120770 a.G a.l i' c1
  obtain ⟨w748634, -, w874698, -⟩ := w823203 _ x1.1
  rw [w303234 a.G a.l i w.1] at w748634 w874698
  have up : ∀ 𝔩, w810138.v089970 γ.1 '' w228282.v460018 𝔩 T' ⊆ w228282.v460018 (w139789 ⊔ w132848 ⊓ w139789.normalizer) (w810138.v089970 γ.1 T') → w228282.v460018 𝔩 T' ⊆ w228282.v460018 𝔪 T' :=
    fun 𝔩 h Z z => w874698.le ⟨_, h ⟨Z, z, rfl⟩, w303234 a.G a.l i z.1⟩
  have s1 := up 𝔫 (w838305.ge.trans (w208748 le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (w183657.2.trans (w208748 le_sup_right _)))
  obtain ⟨w087246, w105579, w358612⟩ := (w973823 𝔪 T' (w748634 w131407)).2.1 T (s1 (w247127.ge (w529582 _ n.1)))
  refine ⟨𝔪, w087246, t2 _ ((w862646 _ u).trans le_sup_left), ?_, not_le.1 fun le => w303567 ?_, w622667 (t1 _ (w684163
    (w167569 m1 (w191347 ((w540013 w066881).v467638 (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨w123794, c2⟩ := w648601 a.G γ (w240665 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (w120770 a.G a.l i c2).2.2 T' w.1
    have := w439676 a x1 w183657.1 inf_le_right (r1 (am'.w831843 a.l)) (by rw [w838305, ← r2, w247127, w965897]; exact Set.image_mono w113447)
      ((w208748 inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [w105579, ← w965897, ← w874698]
    rintro _ ⟨Z, w617143, rfl⟩
    obtain ⟨Z', w020316, rfl⟩ := r2.ge (this w617143)
    rwa [w303234 a.G a.l i w020316.1]
  · have e1 := w875499 a.l n' (w748634 w131407) s1
    have e2 := ((w973823 𝔪 T' (w748634 w131407)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.w536013 g r _ _ _ 𝔲 w200115 T T' s u w564880 w w929072).2.2]
    exact Set.subset_inter ((s2.trans e2).trans w247127.le) (w475049.trans (w208748 (sup_le (w929072.w731507 a.l) (s.le.2.2.2.trans inf_le_left)) _))

end w837530.w767639
