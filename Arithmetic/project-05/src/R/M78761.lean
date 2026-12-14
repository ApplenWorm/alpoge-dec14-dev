import Mathlib
import R.M25534
import R.M47406
import R.M66304
import R.M53536
import R.M84029
import R.M58397
import R.M68617
import R.M69369
import R.M82921
import R.M86799
import R.M86160
import R.M67315
import R.M97060
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w080612 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨CommRingCat.Hom.hom e.hom a, ?_⟩
  simp

private theorem w343463 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Function.Surjective (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) := by
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.coe_comp]
  exact (w080612 (I.subschemeObjIso U)).comp Ideal.Quotient.mk_surjective

theorem w682194 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun U : Y.affineOpens =>
      (⟨I.subschemeι ⁻¹ᵁ (U : Y.Opens), w044898 I U.2⟩ :
        I.subscheme.affineOpens)) ?_ ?_
  · ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : I.subschemeι.base x ∈ (⨆ V : Y.affineOpens, (V : Y.Opens)) := by
      rw [iSup_affineOpens_eq_top Y]
      trivial
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨V, hV⟩
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ _ (w343463 I U)

theorem w762978 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (U : Y.Opens) (x : Y) (hx : x ∈ U) (h : w360251 D U = ⊤) : x ∉ D.support :=
  Scheme.IdealSheafData.w640278 D h hx

private theorem w367263 {R S : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ R)
    (hfg : f ≫ g = 𝟙 R) {I J : Ideal R}
    (hIJ : Ideal.map (CommRingCat.Hom.hom f) I = Ideal.map (CommRingCat.Hom.hom f) J) : I = J := by
  have key : ∀ K : Ideal R,
      Ideal.map (CommRingCat.Hom.hom g) (Ideal.map (CommRingCat.Hom.hom f) K) = K := by
    intro K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hfg, CommRingCat.hom_id, Ideal.map_id]
  rw [← key I, hIJ, key J]

private theorem w323543 {Y : Scheme.{u}} {P : (Y.Opens)ᵒᵖ} (f : P ⟶ P) :
    Y.presheaf.map f = 𝟙 (Y.presheaf.obj P) := by
  have hf : f = 𝟙 P := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hf, CategoryTheory.Functor.map_id]

private theorem w331262 {Y : Scheme.{u}} {P Q R : (Y.Opens)ᵒᵖ}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P) :
    (Y.presheaf.map f ≫ Y.presheaf.map g) ≫ Y.presheaf.map h = 𝟙 (Y.presheaf.obj P) := by
  rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
  exact w323543 _

theorem w784628 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (V : Y.affineOpens) (h : w360251 A (V : Y.Opens) = w360251 B (V : Y.Opens)) :
    A.ideal V = B.ideal V := by
  have : IsAffine (Scheme.Opens.toScheme (V : Y.Opens)) := V.2
  have e : (⊤ : (Scheme.Opens.toScheme (V : Y.Opens)).Opens) ≤
      Scheme.Opens.ι (V : Y.Opens) ⁻¹ᵁ (V : Y.Opens) := by
    intro x _
    exact x.2
  have h' : A.comap (Scheme.Opens.ι (V : Y.Opens)) = B.comap (Scheme.Opens.ι (V : Y.Opens)) := by
    simpa only [w830706] using h
  have hA := AlgebraicGeometry.Scheme.IdealSheafData.w513275 A
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  have hB := AlgebraicGeometry.Scheme.IdealSheafData.w513275 B
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h'] at hA
  refine (w367263
    (Scheme.Hom.appLE (Scheme.Opens.ι (V : Y.Opens)) (V : Y.Opens) ⊤ e)
    (Scheme.Opens.topIso (V : Y.Opens)).hom ?_ (hB.symm.trans hA)).symm
  simp [AlgebraicGeometry.Scheme.Hom.appLE]
  exact w331262 _ _ _

private def w657093 {R : Type*} [CommRing R] (J : Ideal R) (x : R) : Ideal R where
  carrier := {r | r * x ∈ J}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * x ∈ J
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    show (0 : R) * x ∈ J
    rw [zero_mul]
    exact J.zero_mem
  smul_mem' := fun c a ha => by
    show (c • a) * x ∈ J
    rw [smul_eq_mul, mul_assoc]
    exact J.mul_mem_left c ha

private theorem w642971 {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ w657093 J x ↔ r * x ∈ J := Iff.rfl

private theorem w098455 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) J) : ∃ n : ℕ, f ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hx
  obtain ⟨⟨a, m⟩, hxa⟩ := hx
  rw [← map_mul] at hxa
  obtain ⟨c, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hxa
  obtain ⟨q, hq⟩ := m.2
  obtain ⟨p, hp⟩ := c.2
  refine ⟨p + q, ?_⟩
  have key : f ^ (p + q) * x = (c : R) * (x * (m : R)) := by
    rw [← hp, ← hq]; ring
  rw [key, hcx]
  exact J.mul_mem_left _ a.2

private theorem w530037 {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, w360251 A (U i) = w360251 B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨w657093 (B.ideal V) x, w642971 (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, w858944, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      w784628 A B (Y.affineBasicOpen f)
        (w825490 w858944 (h i))
    have := hV.isLocalization_basicOpen f
    have halg : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) =
        (Y.presheaf.map (CategoryTheory.homOfLE (Y.basicOpen_le f)).op).hom := rfl
    have hmem : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) x ∈
        Ideal.map (algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f)))) (B.ideal V) := by
      rw [halg, B.map_ideal_basicOpen V f, ← hAB, ← A.map_ideal_basicOpen V f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n, hn⟩ := w098455 f (B.ideal V) x hmem
    have w060250 : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), w060250⟩, hyg⟩
  have w477261 : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have w538626 : T = ⊤ := by
    rw [← Ideal.span_eq T, w477261]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [w538626]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2

theorem w105865 {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, w360251 A (U i) = w360251 B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (w530037 A B U hU h V)
        (w530037 B A U hU (fun i => (h i).symm) V))

theorem w133505 {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧ w360251 A U = w360251 B U) : A = B := by
  choose U hxU hAB using h
  refine w105865 A B U ?_ hAB
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  exact Opens.mem_iSup.mpr ⟨x, hxU x⟩

private theorem w221041 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : I.subscheme.Opens)
    (e : V ≤ (Opens.map I.subschemeι.base).obj (U : Y.Opens))
    {t : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))} (ht : t ∈ I.ideal U) :
    (CommRingCat.Hom.hom (I.subschemeι.appLE (U : Y.Opens) V e)) t = 0 := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) t = 0 := by
    rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  have hcomp : I.subschemeι.appLE (U : Y.Opens) V e =
      I.subschemeι.app (U : Y.Opens) ≫ I.subscheme.presheaf.map (homOfLE e).op := rfl
  rw [hcomp, CommRingCat.hom_comp, RingHom.comp_apply, happ, map_zero]

private theorem w265573 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens)
    (h1 : (1 : ↑(I.subscheme.presheaf.obj
      (Opposite.op ((Opens.map I.subschemeι.base).obj (U : Y.Opens))))) = 0) :
    I.ideal U = ⊤ := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) 1 = 0 := by
    rw [map_one]
    exact h1
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] at happ
  have h2 := congrArg (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) happ
  have h4 : (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) 0 = 0 := map_zero _
  have h5 := CommRingCat.hom_inv_apply (I.subschemeObjIso U)
      ((Ideal.Quotient.mk (I.ideal U)) (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))))
  have h3 : (Ideal.Quotient.mk (I.ideal U))
      (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))) = 0 :=
    h5.symm.trans (h2.trans h4)
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h3)

theorem w269601 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : w624375 p U m) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (w523757 : H ≤ Z) (hH : w360251 H U = c.w230504 {a})
    (w512847 : w360251 Z U = c.w230504 S)
    (x : X) (hxU : x ∈ U) (w859824 : x ∈ Z.support) : a ∈ S := by
  by_contra ha
  obtain ⟨i, hi⟩ := w695951 m S ha
  have w968761 := c.w301477 hU H {a} hH
  have w615448 : c.v724479 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [w968761]
    refine Ideal.subset_span ⟨a, ?_, rfl⟩
    simp
  have hmem : c.v724479 a ∈ Z.ideal ⟨U, hU⟩ := w523757 ⟨U, hU⟩ w615448
  have hV : IsAffineOpen ((Opens.map Z.subschemeι.base).obj U) :=
    w044898 Z hU
  have w721131 : (c.w417310 hU Z S w512847).v724479 i = 0 := by
    rw [w624375.w275204, hi]
    exact w221041 Z ⟨U, hU⟩ _ _ hmem
  have hnz := w224341 hV (c.w417310 hU Z S w512847) i
  have h1 := (mem_nonZeroDivisors_iff.mp hnz).1 1 (by rw [w721131, zero_mul])
  have htop : Z.ideal ⟨U, hU⟩ = ⊤ := w265573 Z ⟨U, hU⟩ h1
  exact w762978 Z U x hxU
    ((Scheme.IdealSheafData.w628433 Z hU).mpr htop) w859824

private theorem w002121 {X X₁ S : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData)
    (w441061 : j.ker = H) :
    ∃ q : (w138317 π Z H).subscheme ⟶ S,
      q ≫ j = (w138317 π Z H).subschemeι ≫ π := by
  subst w441061
  exact w037096 j π Z

theorem w089932 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ∃ q : (w138317 π Z H).subscheme ⟶ H.subscheme,
      q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π :=
  w002121 π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H)

def w326370 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    (w138317 π Z H).subscheme ⟶ H.subscheme :=
  (w089932 π Z H).choose

theorem w520669 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    w326370 π Z H ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π :=
  (w089932 π Z H).choose_spec

private theorem w540956 {X X₁ S : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData) (w441061 : j.ker = H)
    (hπ : w718279 π Z) (q : (w138317 π Z H).subscheme ⟶ S)
    (hq : q ≫ j = (w138317 π Z H).subschemeι ≫ π) :
    w718279 q (Z.comap j) := by
  subst w441061
  have h2 : q ≫ j = w004064 j π Z ≫ j := by
    rw [hq, w528710]
  have w985840 : q = w004064 j π Z := (cancel_mono j).mp h2
  rw [w985840]
  exact w990697 j π Z hπ

theorem w589743 {X X₁ : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z H : X.IdealSheafData) (hπ : w718279 π Z) :
    w718279 (w326370 π Z H) (Z.comap H.subschemeι) :=
  w540956 π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H) hπ
    (w326370 π Z H) (w520669 π Z H)

theorem w941999 {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A = B) :
    ∃ e : A.subscheme ≅ B.subscheme, e.hom ≫ B.subschemeι = A.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]⟩

private theorem w909428 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x

private theorem w818181 {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : w624375 p₁ U m) (c₂ : w624375 p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.w230504 T = c₂.w230504 T := by
  rw [w624375.w165618, w624375.w165618]
  exact congrArg (fun f => (w774289 k m T).comap f) h

private theorem w069993 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : w624375 p U m)
      (S : Finset (Fin m)) (_ : w360251 Z U = c.w230504 S),
      w360251 H U = ⊤ ∨ ∃ a : Fin m, w360251 H U = c.w230504 {a} ∧
        (w360251 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ w360251 D U = c.w230504 {b}) := by
  obtain ⟨U, hyU, m, c, w691979, S, hinj, hnone, hsome, w512847⟩ := w937731 y hy
  obtain ⟨i, hi, w952469⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have w262220 : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have w846537 : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have w152520 : ∀ t : Fin m, w691979 0 = some t → w360251 H U = c.w230504 {t} := by
    intro t ht
    have h := hsome 0 w262220 t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have w691000 : w691979 0 = none → w360251 H U = ⊤ := by
    intro ht
    have h := hnone 0 w262220 ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, w691979 (i + 1) = some t → w360251 D U = c.w230504 {t} := by
    intro t ht
    have h := hsome (i + 1) w846537 t ht
    simp only [List.getElem_cons_succ] at h
    rw [w952469] at h
    exact h
  have w547519 : w691979 (i + 1) = none → w360251 D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) w846537 ht
    simp only [List.getElem_cons_succ] at h
    rw [w952469] at h
    exact h
  obtain ⟨V, w440107, hyV, w525143⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, w440107, m, c.v243971 w525143, S,
    w575961 w525143 c Z S w512847, ?_⟩
  cases h0 : w691979 0 with
  | none => exact Or.inl (w723250 H w525143 (w691000 h0))
  | some t =>
      refine Or.inr ⟨t, w575961 w525143 c H {t} (w152520 t h0), ?_⟩
      cases h1 : w691979 (i + 1) with
      | none => exact Or.inl (w723250 D w525143 (w547519 h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, w575961 w525143 c D {t'} (hD0 t' h1)⟩
          intro w654578
          subst w654578
          have hz := hinj 0 w262220 (i + 1) w846537 t' h0 h1
          omega

private theorem w270198 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : w718279 π Z)
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) {S : Finset (Fin m)}
    (w512847 : w360251 Z U = c.w230504 S) (w876690 : w360251 H U = ⊤)
    (x : (w138317 π Z H).subscheme)
    (hxU : (w138317 π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := w286857 π c S hπ w512847
    ((w138317 π Z H).subschemeι.base x) hxU
  have htop : w360251 (w138317 π Z H)
      (w966279 π c S hπ w512847 s hs).domain = ⊤ :=
    (w966279 π c S hπ w512847 s hs).w931185 Z H w876690
  exact w762978 (w138317 π Z H)
    (w966279 π c S hπ w512847 s hs).domain
    ((w138317 π Z H).subschemeι.base x) hmem htop
    (w909428 (w138317 π Z H) x)

private theorem w966292 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (w138317 π Z H).subscheme)
    (hx : π.base ((w138317 π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (w138317 π Z H).subscheme.Opens, x ∈ W ∧
      w360251 ((w138317 π Z D).comap (w138317 π Z H).subschemeι) W =
        w360251 (w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (w138317 π Z H).subscheme :=
    w682194 _
  have := w440212 π Z D
  have := w440212 q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have w113849 : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (w138317 π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have w552039 : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have w012153 : ∀ z : (w138317 π Z H).subscheme,
      z ∈ ((w138317 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [w113849, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (w138317 π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((w138317 π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((w138317 π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(w138317 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [w946488 (w138317 π Z H).subschemeι
      (w138317 π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((w138317 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    w034412 π Z D _ w552039,
    ← w946488 (w138317 π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((w138317 π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    w034412 q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ w012153,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]

private theorem w728877 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : w248731 π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (w512847 : w360251 Z U = c.w230504 S)
    (a : Fin m) (ha : a ∈ S) (w994966 : a ≠ s) (hH : w360251 H U = c.w230504 {a})
    (D : X.IdealSheafData)
    (w296089 : w360251 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ w360251 D U = c.w230504 {b})
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π) :
    w360251 ((w138317 π Z D).comap (w138317 π Z H).subschemeι)
        ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) =
      w360251 (w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (w138317 π Z H).subscheme :=
    w682194 _
  have := w440212 π Z D
  have := w440212 π Z H
  have := w440212 q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => w994966 h.symm
  obtain ⟨s', hs'⟩ := w695951 m ({a} : Finset (Fin m)) hsa
  have w863487 : s' ∈ w498641 m S a := w772701 m S a hs hs'
  have hZ' : w360251 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.w417310 hU H {a} hH).w230504 (w498641 m S a) :=
    w589519 c hU Z H S a w512847 hH
  have hFa : w360251 (w138317 π Z H) B.domain = B.w667821.w230504 {a} :=
    B.w188167 Z H hs w512847 a ha w994966 hH
  have w751011 : (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s' hs' q hq).w667821.map
      = (B.w667821.w417310 hB (w138317 π Z H) {a} hFa).map :=
    B.w609061 hU hB Z H hs w512847 a ha w994966 hH s' hs' q hq
  rcases w296089 with w012884 | ⟨b, hba, w826361⟩
  · have hL : w360251 ((w138317 π Z D).comap (w138317 π Z H).subschemeι)
        ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      w475252 (w138317 π Z H) B.domain
        (w138317 π Z D) (B.w931185 Z D w012884)
    have hR : w360251 (w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s'
          hs' q hq).w931185 (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (w475252 H U D w012884)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := w695951 m ({a} : Finset (Fin m)) hb
    have w541904 : w360251 D U = c.w230504 {w677404 m {a} b'} := by
      rw [hb']
      exact w826361
    have w542852 : w360251 (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.w417310 hU H {a} hH).w230504 {b'} :=
      w624375.w886291 c hU H {a} hH b' D w541904
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (w677404 m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : w360251 ((w138317 π Z D).comap (w138317 π Z H).subschemeι)
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine w475252 (w138317 π Z H) B.domain
          (w138317 π Z D) ?_
        rw [B.w841122 Z D hs w512847 b w826361, if_pos hbs]
      have hR : w360251 (w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s'
            hs' q hq).w841122 (Z.comap H.subschemeι)
            (D.comap H.subschemeι) w863487 hZ' b' w542852
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : w360251 ((w138317 π Z D).comap (w138317 π Z H).subschemeι)
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.w667821.w417310 hB (w138317 π Z H) {a} hFa).w230504 {b'} := by
        refine w624375.w886291 B.w667821 hB
          (w138317 π Z H) {a} hFa b' (w138317 π Z D) ?_
        rw [B.w841122 Z D hs w512847 b w826361, if_neg hbs, hb']
      have hR : w360251 (w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((w138317 π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s'
              hs' q hq).w667821.w230504 {b'} := by
        have h := (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s'
            hs' q hq).w841122 (Z.comap H.subschemeι)
            (D.comap H.subschemeι) w863487 hZ' b' w542852
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact w818181
        (B.w667821.w417310 hB (w138317 π Z H) {a} hFa)
        (B.w378699 hU hB Z H hs w512847 a ha w994966 hH s' hs' q hq).w667821
        w751011.symm {b'}

private theorem w088223 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : w718279 π Z)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : w624375 p U m)
    {S : Finset (Fin m)} (w512847 : w360251 Z U = c.w230504 S) {a : Fin m} (ha : a ∈ S)
    (hH : w360251 H U = c.w230504 {a})
    (w296089 : w360251 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ w360251 D U = c.w230504 {b})
    (x : (w138317 π Z H).subscheme)
    (hxU : (w138317 π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (w138317 π Z H).subscheme.Opens, x ∈ W ∧
      w360251 ((w138317 π Z D).comap (w138317 π Z H).subschemeι) W =
        w360251 (w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (w138317 π Z H).subscheme :=
    w682194 _
  have := w440212 π Z H
  obtain ⟨s, hs, hmem⟩ := w286857 π c S hπ w512847
    ((w138317 π Z H).subschemeι.base x) hxU
  have w994966 : a ≠ s := by
    intro w291921
    have w837062 : w360251 H U = c.w230504 {s} := by rw [hH, w291921]
    have hbot := (w966279 π c S hπ w512847 s hs).w156900
      Z H hs w512847 w837062
    have hx0 : x ∈ (w138317 π Z H).subschemeι ⁻¹ᵁ
        (w966279 π c S hπ w512847 s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, w525143, w440107, hxV⟩ :=
    (w966279 π c S hπ w512847 s hs).w128985
      ((w138317 π Z H).subschemeι.base x) hmem
  refine ⟨(w138317 π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact w728877 ((w966279 π c S hπ w512847 s hs).v092244 V w525143)
    hU w440107 Z H hs w512847 a ha w994966 hH D w296089 q hq

theorem w409102 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    (q : (w138317 π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (w138317 π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (w138317 π Z D).comap (w138317 π Z H).subschemeι =
      w138317 q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine w133505 _ _ (fun x => ?_)
  by_cases hx : π.base ((w138317 π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, w869464⟩ :=
      w069993 p Z H E w937731 D hD
        (π.base ((w138317 π Z H).subschemeι.base x)) hx
    rcases w869464 with w876690 | ⟨a, hH, w296089⟩
    · exact (w270198 π Z H hπ c hZc w876690 x hyU).elim
    · exact w088223 π Z H hπ q hq D hU c hZc
        (w269601 hU c Z H S a w523757 hH hZc
          (π.base ((w138317 π Z H).subschemeι.base x)) hyU hx) hH w296089 x hyU
  · exact w966292 π Z H q hq D x hx

theorem w392459 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (H :: E)) (w523757 : H ≤ Z) (hπ : w718279 π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (w138317 π Z D).comap (w138317 π Z H).subschemeι =
      w138317 (w326370 π Z H) (Z.comap H.subschemeι) (D.comap H.subschemeι) :=
  w409102 p π Z H E w937731 w523757 hπ
    (w326370 π Z H) (w520669 π Z H) D hD

end w947660

end
