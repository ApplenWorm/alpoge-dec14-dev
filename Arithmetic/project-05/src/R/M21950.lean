import Mathlib
import R.M20593
import R.M92452
import R.M41228
import R.M29529
import R.M27521
import R.M92275
import R.M27649

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

universe u

private theorem w100416 {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (w428092 : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have w866345 : s ∈ Ideal.map φ I := by
    rw [w428092]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at w866345
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp w866345
  choose a ha hφa using fun i => (gg i).2
  have w434418 : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← w428092]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d w223204 using w434418
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => w223204 i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, w223204 i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem w391114 {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
    (c d : Fin n → ↥Γ(X, V)) (hsum : ∑ i, c i * d i = 1) (w : ↥X) (hw : w ∈ V) :
    ∃ i, w ∈ X.basicOpen (d i) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, (X.presheaf.germ V w hw).hom (d i)
      ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon i ((X.mem_basicOpen (d i) w hw).mpr hu)
  have h1 : (1 : ↥(X.presheaf.stalk w)) ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    have w313712 : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← w313712, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem w335376 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem w323277 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem w823564 {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem w590605 {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← w335376 (U.ι ≫ g) (by simp)]
  exact w323277 U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem w928549 {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, w535888 (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (w248658 g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := w823564 U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := w590605 U g hle hle'
  simp only [w257784, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    w176310]

theorem w665067 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (w846563 : w700544 ((w907316 I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ w446770 I),
      h ≫ w269420.w198080 I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, w477261⟩ := w846563 w
  have w428092 : Ideal.map (w248658 g (V : W.Opens)) I = Ideal.span {s} :=
    (w208721 I g V).symm.trans w477261
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    w100416 I (w248658 g (V : W.Opens)) s w428092 hs
  obtain ⟨i, hi⟩ := w391114 c d hsum w hwV
  have w820612 : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, w248658 g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (w248658 g (V : W.Opens) r) :=
    fun r => w981581 g hUV r
  have hcomp : w248658 g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (w248658 g (V : W.Opens)) :=
    RingHom.ext hres
  have w338363 : Ideal.map (w248658 g (W.basicOpen (d i))) I
      = Ideal.span {w248658 g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (w248658 g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, w428092, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have w818160 : w248658 g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := w928549 (W.basicOpen (d i)) g
  have w728969 : Ideal.map (w535888 ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {w535888 ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (w535888 ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (w248658 g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, w338363, Ideal.map_span, Set.image_singleton, he]
  have w352249 : w535888 ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact w083687 e w818160
  obtain ⟨h, hh, -⟩ :=
    w290972 I ((W.basicOpen (d i)).ι ≫ g) (a i) w728969 w352249
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def w033397 {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem w384325 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (w846563 : w700544 ((w907316 I).comap g)) :
    ∃ h : W ⟶ w446770 I, h ≫ w269420.w198080 I = g := by
  choose U hU h hh using fun w => w665067 I g w846563 w
  have w119278 : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine w016629 _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ w269420.w198080 I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (w907316 I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((w907316 I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact w700544.w664295 w846563 _
  refine ⟨(w033397 U hU).glueMorphisms h (fun x y => w119278 x y), ?_⟩
  refine (w033397 U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (w033397 U hU).ι_glueMorphisms h (fun x y => w119278 x y) x]
  exact hh x

theorem w554761 {R : Type u} [CommRing R] (I : Ideal R) :
    w718279 (w269420.w198080 I) (w907316 I) := by
  refine And.intro (w111048 I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := w384325 I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine w016629 h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end w947660
