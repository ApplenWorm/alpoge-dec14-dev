import Mathlib
import R.M61719
import R.M98547
import R.M19847
import R.M57058
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w071873 {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem w312538 {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (w071873 (inv φ) p _).mp ((w071873 φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (w071873 φ _ a).mpr ?_
      refine (w071873 (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (w071873 (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (w071873 φ q a).mp (ha _ hq)

private theorem w985291 {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have w167635 : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (w312538 (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (w167635 z)))

private theorem w483522 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem w357620 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : w013894 R n x) :
    w013894 S n (fun i => e (x i)) := by
  obtain ⟨w477261, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine w483522 e ?_
    rw [← w477261]
    exact Ideal.subset_span ⟨i, rfl⟩
  have w112245 : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := w483522 e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [w477261]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle w112245, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem w824684 {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : w013894 R n y) :
    w013894 R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem w010306 {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem w976233 {X : Scheme.{u}} (s : w129261 X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.v482225 hij)).hom ≫ s.w011900 j = s.w011900 i := by
  subst hij
  simp

private theorem w197434 {X : Scheme.{u}} {B B' : w129261 X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.v482225 i ≅ B'.v482225 i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (w424931 : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.w058096 i = B.w058096 i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.w011900 i = B.w011900 i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.w019596, B.w019596]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.w877406, B.w877406, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.w058096 n) ≫ B'.w011900 n
      = B.w058096 n ≫ B.w011900 n
    rw [w424931 n hn, Category.assoc, ih hn.le]

private theorem w334762 {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem w919413 {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact w334762 g.inv (I.comap g.hom) hx'

private theorem w862256 {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem w562880 {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem w123496 {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : w628910 (w186931 p S)) :
    w628910 (w186931 (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, w902641, w547959⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have w083233 : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine w824684 n (fun i => w083233 (fs i)) ?_
    exact w357620
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) w902641
  · have h1 : (w186931 (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [w186931, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (w186931 p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [w186931, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, w985291 g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, w547959,
      Ideal.map_span]
    simp [map_prod]

theorem w129261.v472058.symm {X : Scheme.{u}} {B B' : w129261 X}
    (h : B.v472058 B') : B'.v472058 B := by
  obtain ⟨hL, e, h0, w424931, w362383⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.w058096 i
        = B'.w058096 i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact w010306 (e (i + 1) hi') (e i hi'.le) (B.w058096 i)
      (B'.w058096 i) (w424931 i hi')
  have w042049 : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← w362383 i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, w042049⟩

theorem w129261.v472058.trans {X : Scheme.{u}} {B B' B'' : w129261 X}
    (h : B.v472058 B') (h' : B'.v472058 B'') : B.v472058 B'' := by
  obtain ⟨hL, e, h0, w424931, w362383⟩ := h
  obtain ⟨hL', g, w586492, w979259, w707249⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, w586492, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.w058096 i
        = B.w058096 i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, w979259 i hi', ← Category.assoc, w424931 i hi, Category.assoc]
  have w042049 : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, w707249 i hi', w362383 i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, w042049⟩

theorem w129261.v472058.w968313 {X : Scheme.{u}} {B B' : w129261 X}
    (h : B.v472058 B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.v387898 = B.v387898 := by
  obtain ⟨hL, e, h0, w424931, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.v482225 hL), ?_⟩
  rw [w129261.w440137, w129261.w440137, Iso.trans_hom,
    Category.assoc, w976233 B' hL]
  exact w197434 e h0 w424931 B.length le_rfl

theorem w001512.v230986 (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : w129261 X} (h : B.v472058 B') (hB : w001512 k X f B) :
    w001512 k X f B' := by
  obtain ⟨ε, hε⟩ := h.w968313
  obtain ⟨hs, hp, hiso, hd, hc, w937731⟩ := hB
  have w428092 : B'.v387898 = ε.inv ≫ B.v387898 := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have w087246 : AlgebraicGeometry.Smooth (B'.v387898 ≫ f) := by
    have := hs
    rw [w428092, Category.assoc]
    infer_instance
  have w105579 : AlgebraicGeometry.IsProper B'.v387898 := by
    have := hp
    rw [w428092]
    infer_instance
  have w358612 : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.v387898 f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.v387898 ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.v387898 ⁻¹ᵁ f.smoothLocus) ≫ B'.v387898 ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.v387898) ∣_ f.smoothLocus) :=
        w862256 hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.v387898 ⁻¹ᵁ f.smoothLocus))
      (B'.v387898 ∣_ f.smoothLocus)
  have w862949 : Dense (⇑B'.v387898 ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.v387898 ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.v387898 ⁻¹' (f.smoothLocus : Set X)) := by
      rw [w428092]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (w562880 ε.symm)
  have w343697 : B'.w602982 ((w541461 f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, w593471, h0, w424931, w362383⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := w919413 (w593471 i hi'.le) (B'.center i) hx
    rw [w362383 i hi'] at hy
    have w167635 := hc i hi' _ hy
    have w036682 : (w593471 i hi'.le).hom ≫ B'.w011900 i = B.w011900 i :=
      w197434 w593471 h0 w424931 i hi'.le
    have hinv : (w593471 i hi'.le).inv ≫ B.w011900 i = B'.w011900 i := by
      rw [← w036682, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have w107972 : B'.w011900 i x = B.w011900 i ((w593471 i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [w107972]
    exact w167635
  have w330112 : w628910 (w186931 B'.v387898 (w541461 f)) := by
    rw [w428092]
    exact w123496 ε B.v387898 (w541461 f) w937731
  exact ⟨w087246, w105579, w358612, w862949, w343697, w330112⟩

end w947660

end
