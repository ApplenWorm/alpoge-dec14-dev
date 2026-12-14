import Mathlib
import R.M25534
import R.M61719
import R.M98545
import R.M86799
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M38714
import R.M97060
import R.M33473
import R.M63863
import R.M26590
import R.M29073
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace w947660

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem w421644 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ} (f : A ⟶ B)
    (g : B ⟶ C) (f' : A ⟶ D) (g' : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x) := by
  have h1 : (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map (f ≫ g)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x)
      = (Z.presheaf.map (f' ≫ g')).hom x := by
    rw [Functor.map_comp]; rfl
  have h3 : Z.presheaf.map (f ≫ g) = Z.presheaf.map (f' ≫ g') := by
    apply Scheme.w870747
  rw [h1, h2, h3]

private theorem w865906 {Z : Scheme.{u}} (V : Z.Opens) (x : Γ(Z, V)) :
    V.topIso.hom.hom (V.topIso.inv.hom x) = x :=
  V.topIso.commRingCatIsoToRingEquiv.right_inv x

private theorem w717018 {Z : Scheme.{u}} (V : Z.Opens) :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  simp
  apply Scheme.w870747

private theorem w209982 (f : Y ⟶ X) {U W : X.Opens} {V : Y.Opens} (hWU : W ≤ U)
    (e : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hVU = X.presheaf.map (homOfLE hWU).op ≫ f.appLE W V e := by
  rw [Scheme.Hom.map_appLE]

private theorem w969056 {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (e : A ≃+* B) (hf : f.Etale) : (f.comp e.toRingHom).Etale :=
  RingHom.Etale.respectsIso.2 f e hf

private def w531855 (m d : ℕ) :
    ULift.{u} (Fin (m + d)) ≃ ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

private theorem w087251 (m d : ℕ) (j : Fin m) :
    w531855 m d (ULift.up (Fin.castAdd d j)) = Sum.inl (ULift.up j) := by
  simp [w531855]

private theorem w429544 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (h1 : @Algebra.FormallyEtale A B _ _ f.toAlgebra)
    (h2 : @Algebra.FinitePresentation A B _ _ f.toAlgebra) : f.Etale :=
  @Algebra.Etale.mk A B _ _ f.toAlgebra h1 h2

private theorem w609954 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : ∀ x, g (f x) = x) (I : Ideal A) (hI : Ideal.map f I = ⊤) : I = ⊤ := by
  have h2 : Ideal.map g (Ideal.map f I) = I := by
    rw [Ideal.map_map]
    have hc : g.comp f = RingHom.id A := RingHom.ext hgf
    rw [hc, Ideal.map_id]
  rw [hI, Ideal.map_top] at h2
  exact h2.symm

private theorem w227964 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    w360251 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [w830706,
    Scheme.IdealSheafData.w513275 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1,
    hD, Ideal.map_top]
  simp

private theorem w835153 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : w360251 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← Scheme.IdealSheafData.w513275 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, ← w830706, hD]
    simp
  rw [w717018] at h1
  exact w609954 _ V.topIso.hom.hom (w865906 V) _ h1

private theorem w481642 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {V : Y.Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ(Y, V) _ _ (w574930 k (h ≫ p) V) :=
  @w412923 k _ Y (h ≫ p) _ ⟨V, hV⟩ (w574930 k (h ≫ p) V)
    (w689981 k (h ≫ p) V)

private theorem w605991 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} (w333408 : w624375 p W m)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) {d : ℕ}
    (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme) (w090448 : Etale g)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (m + d))) k →+* Γ(Y, V),
      ψ.Etale ∧ (∀ a : k, ψ (MvPolynomial.C a) = w966520 k (h ≫ p) V a) ∧
        ∀ j : Fin m, ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j)))
          = (h.appLE W V e).hom (w333408.v724479 j) := by
  have := w090448
  let _ : Algebra k Γ(X, W) := w574930 k p W
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := w333408.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := w333408.v648322
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    w333408.w808649 hW
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := w909283 hW g
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    w916743 hW hV g
  set χ : MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k →+* Γ(Y, V) :=
    (w107885 hW g).comp
      (w165449.w290470 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)).toRingHom
    with w153302
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) := χ.toAlgebra
  let _ := w165449.w798726 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
  have : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [w165449.w085349]
      rfl)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) :=
    w165449.w858315 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
      Γ(Y, V)
  have w620497 : ∀ a : k, χ (MvPolynomial.C a) = w966520 k (h ≫ p) V a := by
    intro a
    have hc := (w165449.w290470 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W)).commutes a
    rw [MvPolynomial.algebraMap_eq] at hc
    have h1 : w165449.w290470 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.C a) = MvPolynomial.C (w966520 k p W a) := by
      rw [hc, MvPolynomial.algebraMap_apply, w689981]
    rw [w153302]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, w737600 hW h e g hg, w115742]
  have w944510 : ∀ j : Fin m, χ (MvPolynomial.X (Sum.inl (ULift.up j)))
      = (h.appLE W V e).hom (w333408.v724479 j) := by
    intro j
    have h1 : w165449.w290470 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.X (Sum.inl (ULift.up j)))
        = MvPolynomial.C (w165449.v724479 k (ULift.{u} (Fin m)) Γ(X, W)
            (ULift.up j)) := by
      rw [← w165449.w085349]
      exact w165449.w484036 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W) (ULift.up j)
    rw [w153302]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, w333408.w603858 j, w737600 hW h e g hg]
  let _ : Algebra k Γ(Y, V) := w574930 k (h ≫ p) V
  have : Algebra.FiniteType k Γ(Y, V) := w481642 p h hV
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [w689981, MvPolynomial.algebraMap_eq]
      exact (w620497 a).symm)
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V)
  have : IsNoetherianRing (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) :=
    inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have w057175 : χ.Etale := w429544 χ inferInstance inferInstance
  refine ⟨χ.comp (MvPolynomial.renameEquiv k (w531855 m d)).toRingEquiv.toRingHom,
    w969056 χ (MvPolynomial.renameEquiv k (w531855 m d)).toRingEquiv w057175,
    ?_, ?_⟩
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact w620497 a
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [w087251]
    exact w944510 j

private theorem w634034 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {U : X.Opens} {m : ℕ} (c : w624375 p U m) (y : Y) (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (d : ℕ) (c' : w624375 (h ≫ p) V (m + d)) (hVU : V ≤ h ⁻¹ᵁ U),
      IsAffineOpen V ∧ y ∈ V ∧
      (∀ j : Fin m, c'.v724479 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.v724479 j)) ∧
      (∀ D : X.IdealSheafData, w360251 D U = ⊤ → w360251 (D.comap h) V = ⊤) ∧
      (∀ (D : X.IdealSheafData) (S : Finset (Fin m)), w360251 D U = c.w230504 S →
        w360251 (D.comap h) V = c'.w230504 (S.map (Fin.castAddEmb d))) := by
  obtain ⟨W, V, d, e, hW, hV, hyV, hWU, -, g, w090448, w783857⟩ :=
    w683542.w405215 h y U hy ⊤ (by trivial)
  obtain ⟨ψ, w041076, w225531, w727592⟩ := w605991 p h hW (c.v243971 hWU) hV e g w090448 w783857
  have hVU : V ≤ h ⁻¹ᵁ U := fun z hz => hWU (e hz)
  set v : ULift.{u} (Fin (m + d)) → Γ(V.toScheme, ⊤) :=
    fun i => V.topIso.inv.hom (ψ (MvPolynomial.X i)) with w826706
  have w553300 : Etale (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v) :=
    w076996 (h ≫ p) hV ψ w225531 w041076
      (y := fun i => ψ (MvPolynomial.X i)) (hX := fun _ => rfl)
  have w546725 : ∀ j : Fin m,
      (w624375.w430494 (h ≫ p) V v w553300).v724479 (Fin.castAdd d j)
        = ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j))) := by
    intro j
    rw [w624375.w581783, w624375.w462867,
      show (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (Fin.castAdd d j)))
          = v (ULift.up (Fin.castAdd d j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [w826706]
    exact w865906 V _
  refine ⟨V, d, w624375.w430494 (h ≫ p) V v w553300, hVU, hV, hyV, ?_, ?_, ?_⟩
  · intro j
    refine (w546725 j).trans ((w727592 j).trans ?_)
    rw [w624375.w415454 c hWU j]
    have h5 := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, V) => φ.hom (c.v724479 j))
      (w209982 h hWU e hVU)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h5
    exact h5.symm
  · intro D hD
    have h1 : w360251 D W = ⊤ := w723250 D hWU hD
    have h2 : D.ideal ⟨W, hW⟩ = ⊤ := w835153 hW D h1
    have h3 : (D.comap h).ideal ⟨V, hV⟩ = ⊤ := by
      rw [Scheme.IdealSheafData.w513275 D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_top]
    exact w227964 hV (D.comap h) h3
  · intro D S hD
    have h1 : w360251 D W = (c.v243971 hWU).w230504 S :=
      w575961 hWU c D S hD
    have h2 : D.ideal ⟨W, hW⟩
        = Ideal.span ((c.v243971 hWU).v724479 '' (S : Set (Fin m))) :=
      w624375.w301477 (c.v243971 hWU) hW D S h1
    apply w171447 hV
    rw [Scheme.IdealSheafData.w513275 D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_span]
    congr 1
    rw [Finset.coe_map, Set.image_image, Set.image_image]
    have w214820 : ∀ i : Fin m, (h.appLE W V e).hom ((c.v243971 hWU).v724479 i)
        = (w624375.w430494 (h ≫ p) V v w553300).v724479 (Fin.castAddEmb d i) := by
      intro i
      rw [Fin.castAddEmb_apply]
      exact ((w546725 i).trans (w727592 i)).symm
    exact Set.image_congr (fun i _ => w214820 i)

theorem w582324 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] {U : X.Opens} {m : ℕ} (c : w624375 p U m) (y : Y)
    (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (hVU : V ≤ h ⁻¹ᵁ U) (d : ℕ) (c' : w624375 (h ≫ p) V (m + d)),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.v724479 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.v724479 j) := by
  obtain ⟨V, d, c', hVU, hV, hyV, w721131, -, -⟩ := w634034 p h c y hy
  exact ⟨V, hVU, d, c', hV, hyV, w721131⟩

theorem w062436 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (E : List X.IdealSheafData) (hE : w059955 p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    w208929 (h ≫ p) (D.comap h) := by
  obtain ⟨i, hi, w952469⟩ := List.mem_iff_getElem.1 hD
  refine w426211 (D.comap h) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := ((w992416 p E).1 hE).2 (h.base y)
  obtain ⟨V, d, c', _, _, hyV, _, htop, w111982⟩ := w634034 p h c y hxU
  refine ⟨V, hyV, m + d, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [w952469] at h1
      exact htop D h1
  | some t =>
      right
      refine ⟨Fin.castAdd d t, ?_⟩
      have h1 := hsome i hi t hai
      rw [w952469] at h1
      have h2 := w111982 D {t} h1
      rw [Finset.map_singleton, Fin.castAddEmb_apply] at h2
      exact h2

private theorem w431538 (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (E : List X.IdealSheafData) {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (a : ℕ → Option (Fin m))
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → w360251 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      w360251 E[i] U = c.w230504 {t})
    {V : Y.Opens} {d : ℕ} (c' : w624375 (h ≫ p) V (m + d))
    (htop : ∀ D : X.IdealSheafData, w360251 D U = ⊤ → w360251 (D.comap h) V = ⊤)
    (w111982 : ∀ (D : X.IdealSheafData) (S : Finset (Fin m)), w360251 D U = c.w230504 S →
      w360251 (D.comap h) V = c'.w230504 (S.map (Fin.castAddEmb d))) :
    (∀ i < (E.map (fun D => D.comap h)).length, ∀ j < (E.map (fun D => D.comap h)).length,
        ∀ t : Fin (m + d), Option.map (Fin.castAdd d) (a i) = some t →
          Option.map (Fin.castAdd d) (a j) = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length),
          Option.map (Fin.castAdd d) (a i) = none →
          w360251 (E.map (fun D => D.comap h))[i] V = ⊤) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length) (t : Fin (m + d)),
          Option.map (Fin.castAdd d) (a i) = some t →
          w360251 (E.map (fun D => D.comap h))[i] V = c'.w230504 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    have hi' : i < E.length := by simpa using hi
    have hj' : j < E.length := by simpa using hj
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      cases haj : a j with
      | none => rw [haj] at h2; simp at h2
      | some t₂ =>
        rw [hai] at h1
        rw [haj] at h2
        have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
        have e2 : Fin.castAdd d t₂ = t := Option.some.inj h2
        have ht : t₁ = t₂ := (Fin.castAddEmb d).injective (by
          rw [Fin.castAddEmb_apply, Fin.castAddEmb_apply, e1, e2])
        exact hinj i hi' j hj' t₁ hai (by rw [haj, ht])
  · intro i hi hni
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => exact htop _ (hnone i hi' hai)
    | some _ => rw [hai] at hni; simp at hni
  · intro i hi t h1
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      rw [hai] at h1
      have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
      have h2 := w111982 _ {t₁} (hsome i hi' t₁ hai)
      rw [Finset.map_singleton, Fin.castAddEmb_apply, e1] at h2
      exact h2

theorem w138457 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    w059955 (h ≫ p) (E.map (fun D => D.comap h)) := by
  rw [w992416]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, w341762, rfl⟩ := hD
    exact w062436 p h E hE D₀ w341762
  · intro y
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := ((w992416 p E).1 hE).2 (h.base y)
    obtain ⟨V, d, c', _, _, hyV, _, htop, w111982⟩ := w634034 p h c y hxU
    have hL := w431538 p h E c a hinj hnone hsome c' htop w111982
    exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i),
      hL.1, hL.2.1, hL.2.2⟩

theorem w045017 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (H : X.IdealSheafData) (hH : w059955 p [H]) :
    w059955 (h ≫ p) [H.comap h] := by
  have hcomp := w138457 p h [H] hH
  rw [List.map_cons, List.map_nil] at hcomp
  exact hcomp

private theorem w243460 (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y)
    (hy : y ∈ (I.comap f).support) : f.base y ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
  exact hy

theorem w462677 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (w512847 : w537593 p Z E) :
    w537593 (h ≫ p) (Z.comap h) (E.map (fun D => D.comap h)) := by
  intro y hy
  have w859824 : h.base y ∈ Z.support := w243460 h Z y hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := w512847 (h.base y) w859824
  obtain ⟨V, d, c', _, _, hyV, _, htop, w111982⟩ := w634034 p h c y hxU
  have hL := w431538 p h E c a hinj hnone hsome c' htop w111982
  exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i), S.map (Fin.castAddEmb d),
    hL.1, hL.2.1, hL.2.2, w111982 Z S hZU⟩

end w947660
