import P.M41485
import P.M14126
import P.M40658

namespace w523715

open CategoryTheory NumberField IntermediateField w807688 w595962

theorem w025297 {K : w186652} {A B : w864268 K} (f : A.toGrp ≅ B.toGrp) :
    w926949 A.w944370 B.w944370 :=
  ⟨(Grp.forget _).mapIso f, AddMonoidHom.mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    (fun P Q => MonObj.mul_comp P.hom Q.hom f.hom.hom.hom), fun _ => rfl⟩

theorem w951752 {L b} (h : w937766 L b) : w604030 L b := by
  refine ⟨w763236 h.1, fun α _ δ d o => ?_⟩
  have e {x} {A : w864268 ℚ⟮α⟯} : w807485 x A ↔ w595962.w807485 x A.w944370 :=
    and_congr_right' (and_congr_right' w892896)
  exact (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)).imp fun k A B p q =>
      ⟨fun f => k _ _ (e.1 p) (e.1 q) (w025297 f)⟩

theorem w586261 (h : w595962.w849003) : w849003 := fun c => (h c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, w951752 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => w951752 (h.2 b)⟩

end w523715
