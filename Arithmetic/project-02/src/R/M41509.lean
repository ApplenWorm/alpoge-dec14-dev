import Mathlib
import R.M16686

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace w947660

private def w344751 (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def w327781 {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, w344751 X₁ X₂ i ⟶ w344751 Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def w904212 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, w344751 X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def w816639 (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ w344751 X₁ X₂ :=
  Limits.Sigma.ι (w344751 X₁ X₂) ⟨true⟩

private noncomputable def w312859 (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ w344751 X₁ X₂ :=
  Limits.Sigma.ι (w344751 X₁ X₂) ⟨false⟩

private theorem w056864 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    w816639 X₁ X₂ ≫ Limits.Sigma.desc (w904212 f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (w904212 f₁ f₂) ⟨true⟩

private theorem w043538 {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    w312859 X₁ X₂ ≫ Limits.Sigma.desc (w904212 f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (w904212 f₁ f₂) ⟨false⟩

private theorem w919687 {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    w816639 P₁ P₂ ≫ Limits.Sigma.map (w327781 a₁ a₂) = a₁ ≫ w816639 X₁ X₂ :=
  Limits.Sigma.ι_map (w327781 a₁ a₂) ⟨true⟩

private theorem w928236 {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    w312859 P₁ P₂ ≫ Limits.Sigma.map (w327781 a₁ a₂) = a₂ ≫ w312859 X₁ X₂ :=
  Limits.Sigma.ι_map (w327781 a₁ a₂) ⟨false⟩

private theorem w050225 {X₁ X₂ Z : Scheme.{u}} (f g : (∐ w344751 X₁ X₂) ⟶ Z)
    (ht : w816639 X₁ X₂ ≫ f = w816639 X₁ X₂ ≫ g)
    (hf : w312859 X₁ X₂ ≫ f = w312859 X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def w272912 (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ w344751 X₁ X₂ where
  hom := coprod.desc (w816639 X₁ X₂) (w312859 X₁ X₂)
  inv := Limits.Sigma.desc (w904212 (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, w056864, Category.comp_id]
    · rw [coprod.inr_desc_assoc, w043538, Category.comp_id]
  inv_hom_id := by
    apply w050225
    · rw [← Category.assoc, w056864, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, w043538, coprod.inr_desc, Category.comp_id]

private theorem w139923 (X₁ X₂ : Scheme.{u}) :
    (w272912 X₁ X₂).hom = coprod.desc (w816639 X₁ X₂) (w312859 X₁ X₂) := rfl

private noncomputable def w946170 (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem w978054 (P : Scheme.{u}) :
    (w946170 P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def w429770 (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem w149905 (P : Scheme.{u}) :
    (w429770 P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def w386510 {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem w590783 {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {w805198 : P' ⟶ X'} {w604218 : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (w188036 : P' ≅ P) (w417174 : X' ≅ X)
    (h1 : w805198 ≫ w417174.hom = w188036.hom ≫ fst) (h2 : w417174.hom ≫ f = f')
    (h3 : w188036.hom ≫ snd = w604218) : IsPullback w805198 w604218 f' g := by
  have w098041 : CommSq w417174.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback w417174.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso w098041
  have w586911 := h.paste_horiz hX
  have w955569 : CommSq w188036.hom (w188036.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback w188036.hom (w188036.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso w955569
  have w651658 := hP.paste_horiz w586911
  have hfst : w805198 = w188036.hom ≫ fst ≫ w417174.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using w651658

theorem w025286 {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (w327781 a₁ a₂ i) (w904212 b₁ b₂ i) (w904212 f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := w187871 u (w344751 X₁ X₂) (w344751 P₁ P₂)
      (w327781 a₁ a₂) (w904212 b₁ b₂) (w904212 f₁ f₂) hsq
  have w926895 : coprod.map a₁ a₂ ≫ (w272912 X₁ X₂).hom
      = (w272912 P₁ P₂).hom ≫ Limits.Sigma.map (w327781 a₁ a₂) := by
    simp only [w139923]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, w919687]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, w928236]
  have E2 : (w272912 X₁ X₂).hom ≫ Limits.Sigma.desc (w904212 f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [w139923]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, w056864, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, w043538, coprod.inr_desc]
  have w209888 : (w272912 P₁ P₂).hom ≫ Limits.Sigma.desc (w904212 b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [w139923]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, w056864, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, w043538, coprod.inr_desc]
  exact w590783 key (w272912 P₁ P₂) (w272912 X₁ X₂) w926895 E2 w209888

theorem w222512 {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (w025286 a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem w138358 {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have w332889 : IsInitial s.pt := w386510 (h s.pt s.fst s.snd s.condition)
  refine ⟨w332889.to _, w332889.hom_ext _ _, w332889.hom_ext _ _, ?_⟩
  intro m _ _
  exact w332889.hom_ext _ _

theorem w604259 {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have w709421 : IsPullback (initial.to F) (initial.to Y') r u :=
    w138358 r u hF
  have key := w025286 a (initial.to F) b (initial.to Y') q r u hsq w709421
  have w926895 : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (w946170 P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, w978054, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have w209888 : (w946170 P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [w978054, coprod.inl_desc]
  exact w590783 key (w946170 P) (Iso.refl (X ⨿ F)) w926895 E2 w209888

theorem w579270 {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have w709421 : IsPullback (initial.to F) (initial.to Y') r u :=
    w138358 r u hF
  have key := w025286 (initial.to F) a (initial.to Y') b r q u w709421 hsq
  have w926895 : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (w429770 P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, w149905, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have w209888 : (w429770 P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [w149905, coprod.inr_desc]
  exact w590783 key (w429770 P) (Iso.refl (F ⨿ X)) w926895 E2 w209888

end w947660
