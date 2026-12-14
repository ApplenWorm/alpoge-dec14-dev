import Mathlib
import R.M94334
import R.M97060
import R.M29553
import R.M93611
import R.M44920
import R.M47355
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w321517

abbrev w817558 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) : X.Opens :=
  (Opens.map e.hom.base).obj U

private theorem w099226 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker I.subschemeι
      ≤ Scheme.Hom.ker ((I.comap f.hom).subschemeι ≫ f.hom) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.IdealSheafData.le_map_comap I f.hom

private theorem w634440 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker (I.comap f.hom).subschemeι
      ≤ Scheme.Hom.ker (I.subschemeι ≫ f.inv) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  have h : (I.comap f.hom).comap f.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 := Scheme.IdealSheafData.le_map_comap (I.comap f.hom) f.inv
  rw [h] at h2
  exact h2

private theorem w007481 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    ∃ g : (I.comap f.hom).subscheme ≅ I.subscheme,
      g.hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by
  have hc := IsClosedImmersion.lift_fac I.subschemeι
    ((I.comap f.hom).subschemeι ≫ f.hom) (w099226 f I)
  have hd := IsClosedImmersion.lift_fac (I.comap f.hom).subschemeι
    (I.subschemeι ≫ f.inv) (w634440 f I)
  set c := IsClosedImmersion.lift I.subschemeι ((I.comap f.hom).subschemeι ≫ f.hom)
    (w099226 f I)
  set d := IsClosedImmersion.lift (I.comap f.hom).subschemeι (I.subschemeι ≫ f.inv)
    (w634440 f I)
  refine ⟨⟨c, d, ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (I.comap f.hom).subschemeι, Category.assoc, hd, ← Category.assoc, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hc, ← Category.assoc, hd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

def w347903 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap f.hom).subscheme ≅ I.subscheme :=
  (w007481 f I).choose

@[reassoc]
theorem w022699 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (w347903 f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom :=
  (w007481 f I).choose_spec

@[reassoc]
theorem w146081 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (w817558 e U).ι ≫ e.hom = (w991968 e U).hom ≫ U.ι := by
  rw [w631878, Scheme.Hom.resLE_comp_ι]

@[reassoc]
theorem w584639 {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (w991968 e U).hom).subschemeι ≫ (w817558 e U).ι ≫ e.hom
      = (w347903 (w991968 e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [w146081, ← Category.assoc, ← w022699, Category.assoc]

private theorem w134281 {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := w067517 g J 1
  rw [w963733, w963733] at h
  exact h

private theorem w607579 {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [w134281, w134281]
  exact Set.preimage_mono h

private theorem w451923 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp

private theorem w418061 {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {T : Set α} (hT : T ∈ irreducibleComponents α) :
    ⇑h '' T ∈ irreducibleComponents β := by
  have w102701 : IsIrreducible (⇑h '' T) := hT.1.image _ h.continuous.continuousOn
  refine ⟨w102701, ?_⟩
  intro S hS hsub
  have h2 : ⇑h.symm '' S = ⇑h ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨h y, hy, by simp⟩
  have hpre : IsIrreducible (⇑h ⁻¹' S) := by
    rw [← h2]
    exact hS.image _ h.symm.continuous.continuousOn
  have w894881 : T ⊆ ⇑h ⁻¹' S := fun y hy => hsub ⟨y, hy, rfl⟩
  have h3 : ⇑h ⁻¹' S ⊆ T := hT.2 hpre w894881
  intro y hy
  refine ⟨h.symm y, h3 ?_, by simp⟩
  simpa using hy

private theorem w796541 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (w817558 e V).ι = (A.comap V.ι).comap (w991968 e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, w146081]

private theorem w680832 {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (w347903 r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    w022699]

private theorem w515898 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (w817558 e V).ι).support :
        Set ↥(w817558 e V).toScheme)
      ⊆ ((B.comap (w991968 e V).hom).support : Set ↥(w817558 e V).toScheme) := by
  rw [w796541]
  exact w607579 (w991968 e V) h

private theorem w600383 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (w991968 e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (w817558 e V).ι).support :
        Set ↥(w817558 e V).toScheme)) := by
  rw [w796541, w134281 (w991968 e V) (A.comap V.ι), ← w451923,
    ← w022699, w451923]
  exact h.preimage (w347903 (w991968 e V) B).hom.continuous

private theorem w742536 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (w991968 e V).hom).subschemeι ≫ (w817558 e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(w347903 (w991968 e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← w451923, ← w451923, Category.assoc, w584639]

private theorem w524775 {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h

private theorem w248062 {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem w659980 {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (w094256 : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        w094256.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (w991968 e V).hom).subscheme)
    (hx : ((B.comap (w991968 e V).hom).subschemeι ≫ (w817558 e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (w991968 e V).hom).subscheme.Opens, x ∈ O ∧
      (w094256.comap (w347903 (w991968 e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (w817558 e V).ι).comap
          (B.comap (w991968 e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((w347903 (w991968 e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have w145499 : x ∈ ⇑(w347903 (w991968 e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← w742536 e V B Mem] at w145499
    exact w145499
  obtain ⟨O, w538510, hO⟩ := h ((w347903 (w991968 e V) B).hom.base x) hx'
  refine ⟨w817558 (w347903 (w991968 e V) B) O, w538510, ?_⟩
  rw [w796541, w796541, w680832, w796541, hO]

private theorem w120010 {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (w094256 : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      w515323 T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (w094256.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    w515323 (B.comap (w991968 e V).hom).subscheme
      ((B.comap (w991968 e V).hom).subschemeι ≫ (w817558 e V).ι ≫ e.hom ≫ p)
      (w094256.comap (w347903 (w991968 e V) B).hom) μ
      (⇑((B.comap (w991968 e V).hom).subschemeι ≫ (w817558 e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (w817558 e V).ι).comap
        (B.comap (w991968 e V).hom).subschemeι) := by
  have ht := h (B.comap (w991968 e V).hom).subscheme (w347903 (w991968 e V) B)
  rw [← w584639_assoc, ← w742536, ← w680832,
    ← w796541] at ht
  exact ht

theorem w561387 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : w208929 q D) : w208929 (e.hom ≫ q) (D.comap e.hom) := by
  rw [w887372] at h ⊢
  exact ⟨h.1.w619923 e, w167032 q e D h.2⟩

theorem w887195 {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) (h : w208929 (U.ι ≫ p) H) :
    w208929 ((w817558 e U).ι ≫ e.hom ≫ p) (H.comap (w991968 e U).hom) := by
  have h' := w561387 (U.ι ≫ p) (w991968 e U) H h
  rwa [← Category.assoc, ← w146081, Category.assoc] at h'

theorem w941068 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : w378854 I) : w378854 (I.comap f.hom) := by
  rw [w027300] at h ⊢
  intro T hT hsub
  refine h (⇑f.hom.base '' T) ?_ ?_
  · exact w418061 (Scheme.homeoOfIso f) hT
  · rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ ((I.comap f.hom).support : Set ↥X) := hsub hx
    rw [w134281 f I] at hx'
    exact hx'

end w321517

theorem w052762 : w735904.{u} := by
  intro k inst W p N μ Mem Z U hU H hH w055025 w208075 J w979399 w948225 w218904 w396427 w079955 W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [w321517.w134281 e Z] at h1
    exact h1
  refine w082766.v478784
    (fun z' hz' => w321517.w817558 e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (w991968 e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => w321517.w887195 p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => w321517.w515898 e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (w055025 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => w321517.w515898 e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (w208075 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun w094256 => w094256.comap (w321517.w347903
        (w991968 e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine w321517.w600383 e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (w979399 (e.hom.base z') (hsupp z' hz') ?_)
    exact w321517.w524775 _ hnone
  · intro z' hz' w295680 heq
    obtain ⟨w094256, w276914, rfl⟩ := w321517.w248062 _ heq
    exact w321517.w941068 _ w094256
      (w948225 (e.hom.base z') (hsupp z' hz') w094256 w276914)
  · intro z' hz' w295680 heq x hx
    obtain ⟨w094256, w276914, rfl⟩ := w321517.w248062 _ heq
    exact w321517.w659980 e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) w094256
      (w218904 (e.hom.base z') (hsupp z' hz') w094256 w276914) x hx
  · intro z' hz' w295680 heq
    obtain ⟨w094256, w276914, rfl⟩ := w321517.w248062 _ heq
    exact w321517.w120010 p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) w094256
      (w079955 (e.hom.base z') (hsupp z' hz') w094256 w276914)

theorem w515323.w519220 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : w515323 W p I m Mem Z) :
    w515323 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w515323.w619923 w052762 e h

theorem w082766.w519220 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : w082766 W p N μ Mem Z) :
    w082766 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w082766.w619923 w052762 e h

theorem w515323.w338572 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : w515323 W p I m Mem Z) :
    w515323 W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w515323.w593881 w052762 e hp h

theorem w082766.w338572 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : w082766 W p N μ Mem Z) :
    w082766 W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  w082766.w593881 w052762 e hp h

end w947660

end
