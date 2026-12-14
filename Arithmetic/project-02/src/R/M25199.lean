import Mathlib
import R.M92452
import R.M94334
import R.M61719
import R.M08729
import R.M59985
import R.M20984
import R.M97060
import R.M88821
import R.M08767
import R.M24582
import R.M43004
import R.M30912
import R.M04974
import R.M76036
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w817288 {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem w300219 {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := w817288 i (Scheme.Hom.ker i) rfl
  obtain ⟨e', w681963⟩ := w817288 i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [w681963, Category.comp_id]⟩
  have h2 := w572117 (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ w163260 (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev w404429 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) :
    (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (w211490 k M p).base).obj U

theorem w221036 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ w918657 k M p) ⊆ Set.range ⇑(w404429 k M p U).ι := by
  have hcomp : (U.ι ≫ w918657 k M p) ≫ w211490 k M p = U.ι := by
    rw [Category.assoc, w636731, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (w211490 k M p) ((U.ι ≫ w918657 k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ w776099 k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ w918657 k M p) x ∈ w404429 k M p U := by
    show (w211490 k M p) ((U.ι ≫ w918657 k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ w918657 k M p) x, hmem⟩, rfl⟩

private theorem w442067 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (w404429 k M p U).ι = U.ι ≫ w918657 k M p ∧
      z ≫ (w211490 k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (w404429 k M p U).ι (U.ι ≫ w918657 k M p)
        (w221036 k M p U) ≫ (w211490 k M p ⁻¹ᵁ U).ι =
      U.ι ≫ w918657 k M p :=
    IsOpenImmersion.lift_fac (w404429 k M p U).ι (U.ι ≫ w918657 k M p)
      (w221036 k M p U)
  refine ⟨IsOpenImmersion.lift (w404429 k M p U).ι (U.ι ≫ w918657 k M p)
      (w221036 k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, w636731, Category.comp_id]

def w327793 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) :=
  (w442067 k M p U).choose

@[simp]
theorem w596978 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) :
    w327793 k M p U ≫ (w404429 k M p U).ι = U.ι ≫ w918657 k M p :=
  (w442067 k M p U).choose_spec.1

@[simp]
theorem w781782 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : w776099 k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    w327793 k M p U ≫ (w404429 k M p U).ι ≫ g = U.ι ≫ w918657 k M p ≫ g := by
  rw [← Category.assoc, w596978, Category.assoc]

@[simp]
theorem w453284 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) :
    w327793 k M p U ≫ (w211490 k M p ∣_ U) = 𝟙 _ :=
  (w442067 k M p U).choose_spec.2

@[simp]
theorem w426082 (k : Type u) [Field k] (M p : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    w327793 k M p U ≫ (w211490 k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, w453284, Category.id_comp]

theorem w258274 (k : Type u) [Field k] (M p c : ℕ)
    (U : (w776099 k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ w776099 k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ w643991 k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ w643991 k (ULift.{u, 0} (Fin M))) :
    IsPullback (w327793 k M p U) q (w686238 k M p c U q) (w918657 k c p) := by
  have hcomm : w327793 k M p U ≫ w686238 k M p c U q = q ≫ w918657 k c p := by
    refine (w525690 k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← w972532 k M p c U q hq]
      simp
    · rw [Category.assoc, w507323, w781782,
        w621087, Category.assoc, w621087,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (w327793 k M p U ≫ (w211490 k M p ∣_ U)) q q
      (w918657 k c p ≫ w211490 k c p) := by
    rw [w453284, w636731]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (w057448 k M p c U q hq).flip

private theorem w785748 {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ w776099 k n) (i : n) :
    w317148 (a ≫ g) i = a.appTop (w317148 g i) := rfl

theorem w971441 (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ w776099 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, w317148 a ⟨Sum.inr j⟩ = 0) :
    a ≫ w211490 k M p ≫ w918657 k M p = a := by
  have w257393 : (a ≫ w211490 k M p ≫ w918657 k M p) ≫
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, w167544, w999847]
  have w721131 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      w317148 (a ≫ w211490 k M p ≫ w918657 k M p) i = w317148 a i := by
    rintro ⟨i | j⟩
    · rw [w785748, w785748,
        w819400, w559452, w817222]
    · rw [w785748, w785748,
        w930754, ha j]
      simp
  exact AffineSpace.hom_ext w257393 w721131

def w374198 (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem w419420 (c p : ℕ) (i : Fin c) :
    w374198.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem w150213 (c p : ℕ) (j : Fin p) :
    w374198.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem w445154 (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    w317148 (w128138 e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [w317148]

theorem w846665 (k : Type u) [Field k] (c p : ℕ) :
    w249213 k c ≫ w918657 k c p ≫
        (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom =
      w249213 k (c + p) := by
  refine w075869 k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = w374198.{u} c p j :=
      ⟨(w374198.{u} c p).symm i, ((w374198.{u} c p).apply_symm_apply i).symm⟩
    have h1 : w317148 (w918657 k c p ≫
        (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom)
          (w374198.{u} c p j) = w317148 (w918657 k c p) j := by
      rw [w785748, w445154,
        Equiv.symm_apply_apply, w817222]
    rw [w785748, h1]
    obtain ⟨a | b⟩ := j
    · rw [w819400]
      exact w879003 k c (ULift.up a)
    · rw [w930754]
      simp

theorem w359917 (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (w249213 k c ≫ w918657 k c p) =
      (w774289 k (c + p) Finset.univ).comap
        (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (w249213 k c ≫ w918657 k c p) (w249213 k (c + p))
      (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          w846665 k c p]⟩
  have h1 := w900051 hsq
  rw [w610033] at h1
  exact h1

namespace w368123

private theorem w068203 {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem w048473 (w387345 : w650846.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : w368123 (w643991 k (ULift.{u, 0} (Fin M))) ρ c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ w918657 k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, w652852, w771828, w441061⟩ := h x
  have : AlgebraicGeometry.Smooth q := w652852
  have w759481 : (Scheme.Hom.ker ρ).comap U.ι = (w774289 k c Finset.univ).comap q := w441061
  have hs : IsPullback (w327793 k M p U ≫ (w211490 k M p ∣_ U)) U.ι U.ι
      (w918657 k M p ≫ w211490 k M p) := by
    rw [w453284, w636731]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (w327793 k M p U) U.ι (w404429 k M p U).ι (w918657 k M p) :=
    IsPullback.of_right hs (w596978 k M p U)
      (isPullback_morphismRestrict (w211490 k M p) U)
  obtain ⟨a₀, hB⟩ := w300219 ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have w537358 := hB.flip.paste_horiz hA
  have w347809 : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (w249213 k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, w610033]
    exact w759481
  obtain ⟨c₁, hC⟩ := w300219 (w249213 k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q w347809
  have w390048 := hC.flip.paste_horiz (w258274 k M p c U q w771828)
  have w378879 : IsPullback (𝟙 (w404429 k M p U).toScheme) (w686238 k M p c U q)
      (w686238 k M p c U q ≫
        (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom)
      (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have w289206 : (w249213 k c ≫ w918657 k c p) ≫
      (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom =
      w249213 k (c + p) := by
    rw [Category.assoc, w846665]
  have w785563 := w390048.paste_horiz w378879
  rw [Category.comp_id, w289206] at w785563
  refine ⟨w404429 k M p U, ?_, w686238 k M p c U q ≫
      (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (w211490 k M p) ((ρ ≫ w918657 k M p) x) ∈ U
    have hx1 : (w211490 k M p) ((ρ ≫ w918657 k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ w776099 k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ w918657 k M p) ≫ w211490 k M p = ρ by
          rw [Category.assoc, w636731, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (w686238 k M p c U q) :=
      w850167 w387345 k M p c U q w771828
    infer_instance
  · rw [Category.assoc, w813007, w842113]
  · show (Scheme.Hom.ker (ρ ≫ w918657 k M p)).comap (w404429 k M p U).ι =
      (w774289 k (c + p) Finset.univ).comap (w686238 k M p c U q ≫
        (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← w068203 (ρ ≫ w918657 k M p)
        (w404429 k M p U).ι _ _ w537358.flip,
      w068203 (w249213 k (c + p))
        (w686238 k M p c U q ≫
          (w128138 (w374198.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ w785563.flip,
      w610033]

theorem w995248 (w387345 : w650846.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : w368123 (w643991 k (ULift.{u, 0} (Fin M))) ρ c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ w918657 k M p ≫
        (w128138 (w374198.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := w048473 w387345 k ρ p h
  have h2 := h1.w676922
    (w128138 (w374198.{u} M p) (Spec (CommRingCat.of k)))
    (w643991 k (ULift.{u, 0} (Fin (M + p))))
    (w813007 k (w374198.{u} M p))
  rwa [Category.assoc] at h2

end w368123

end w947660

end
