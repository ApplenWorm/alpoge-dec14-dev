import Mathlib
import R.M92452
import R.M25534
import R.M43690
import R.M86160
import R.M88175
import R.M97060
import R.M70167
import R.M26590
import R.M29553
import R.M55916
import R.M95754
import R.M29073
import R.M32899
import R.M25282
import R.M17658
import R.M18840
import R.M80962
import R.M85184

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w618378 {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section w874488

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem w750804 (c : w624375 p U m) (j : Fin m) :
    U.topIso.hom.hom (c.w755589 j) = c.v724479 j :=
  rfl

private theorem w248482 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.w870747 ..

private theorem w584274 {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : w884290 V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (w884290 V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (w884290 V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : w884290 V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have w247376 : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (w248482 V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (w884290 V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (w884290 V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (w884290 V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (w884290 V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (w884290 V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply w247376
  have hmem : w884290 V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (w884290 V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem w738967 {n : ℕ} (c₁ c₂ : w624375 p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (w721131 : ∀ i : Fin n, i ≠ j → c₁.v724479 i = c₂.v724479 i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    w038340 c₁ c₂ x hx := by
  refine w817230 c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.v724479 j) = c₁.w755589 j :=
      Iso.hom_inv_id_apply U.topIso (c₁.w755589 j)
    have e2 : U.topIso.inv.hom (c₂.v724479 j) = c₂.w755589 j :=
      Iso.hom_inv_id_apply U.topIso (c₂.w755589 j)
    have h1 := w584274 U x hx (by trivial) (c₁.v724479 j) hg₁
    have h2 := w584274 U x hx (by trivial) (c₂.v724479 j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := w721131 i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.w755589 i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.w755589 i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.w755589 i = c₂.w755589 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.w755589 i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.w755589 i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem w056102 {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : w624375 p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.v724479 i = c₂.v724479 i) :
    c₁.w230504 S = c₂.w230504 S := by
  have w581553 : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.w755589 i = c₂.w755589 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.w755589 i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.w755589 i)))
    exact key
  rw [w624375.w165618, w624375.w165618, w583822,
    Scheme.IdealSheafData.w062150, Scheme.IdealSheafData.w062150,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end w874488

private theorem w932275 {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem w967784 {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem w314623 {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (w787969 I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (w787969 I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem w194482 {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem w350944 {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem w572993 {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have w484628 : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.w870747 ..
  have w382133 : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [w484628, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [w382133]
    exact Category.comp_id _
  rw [hcomp, w248482 U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem w757714 (w219224 : Type u) [Field w219224] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra w219224 R] [Algebra (MvPolynomial ι w219224) R] [IsScalarTower w219224 (MvPolynomial ι w219224) R]
    [Algebra.FormallyEtale (MvPolynomial ι w219224) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : w219224, φ (algebraMap (MvPolynomial ι w219224) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι w219224) R (MvPolynomial.C c)))
    (w713276 : ∀ i : ι, i ≠ j → φ (w165449.v724479 w219224 ι R i)
      = φ' (w165449.v724479 w219224 ι R i))
    (hj : φ (w165449.v724479 w219224 ι R j) + φ b
      = φ' (w165449.v724479 w219224 ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * w516337 w219224 J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ w133950 : Ideal B, φ b ∈ w133950 → ∀ f : R, φ f - φ' f ∈ w133950) := by
  classical
  have hD1 : (w165449.w175951 w219224 ι R j) (w165449.v724479 w219224 ι R j) = 1 :=
    w165449.w486789 w219224 ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (w165449.w175951 w219224 ι R j) (w165449.v724479 w219224 ι R i) = 0 :=
    fun i hi => w165449.w484034 w219224 ι R j i (Ne.symm hi)
  have w134881 : ∀ c : w219224, (w165449.w175951 w219224 ι R j)
      (algebraMap (MvPolynomial ι w219224) R (MvPolynomial.C c)) = 0 := by
    intro c
    have w428092 : algebraMap (MvPolynomial ι w219224) R (MvPolynomial.C c) = algebraMap w219224 R c := by
      rw [IsScalarTower.algebraMap_apply w219224 (MvPolynomial ι w219224) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [w428092]
    exact Derivation.map_algebraMap _ c
  have w329077 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      v621234.w817231 φ (w165449.w175951 w219224 ι R j) (φ b) N
          (algebraMap (MvPolynomial ι w219224) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι w219224) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have w734129 : algebraMap (MvPolynomial ι w219224) R (MvPolynomial.X i)
        = w165449.v724479 w219224 ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [w734129, w293237,   pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (w165449.v724479 w219224 ι R i)
            - φ' (w165449.v724479 w219224 ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [w713276 i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [w734129, w160732 φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [w734129, w160732 φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          w713276 i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := w828534 (k := w219224) (ι := ι) φ φ'
    (w165449.w175951 w219224 ι R j) (φ b) hβ hconst w134881 w329077
  have : Algebra.FormallyUnramified (MvPolynomial ι w219224) R := inferInstance
  refine ⟨fun M J w774095 w354958 => ?_, fun w133950 w577920 f => ?_⟩
  · exact w651287 (MvPolynomial ι w219224) φ φ'
      (w165449.w175951 w219224 ι R j) (φ b) b J hcong hβ hrep rfl
      (w844857 w219224 M J (w165449.w175951 w219224 ι R j) b w354958 w774095)
  · exact w516773 (MvPolynomial ι w219224) φ φ'
      (w165449.w175951 w219224 ι R j) (φ b) hcong hβ hrep w133950 w577920 f

private theorem w284600 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : w624375 p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = w202473 k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (w202473 k p x a) = φ' (w202473 k p x a))
    (w713276 : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.v724479 i))
      = φ' ((X.presheaf.germ U x hx).hom (c.v724479 i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.v724479 j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.v724479 j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * w516337 k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ w133950 : Ideal B, φ b ∈ w133950 → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ w133950) := by
  classical
  let w798136 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.w501774)
  have w796629 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show w202473 k p x a
      = (X.presheaf.germ U x hx).hom (c.w501774 (MvPolynomial.C a))
    rw [w624375.w909018, w119671]
  have w608883 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let w609335 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let w929190 : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.w808649 hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      w165449.v724479 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.v724479 i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.w501774 (MvPolynomial.X (ULift.up i))) = _
    rw [w624375.w162317]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = w202473 k p x a := by
      show (X.presheaf.germ U x hx).hom (c.w501774 (MvPolynomial.C a)) = _
      rw [w624375.w909018, w119671]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (w165449.v724479 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (w165449.v724479 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact w713276 i hij
  have hj' : φ (w165449.v724479 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (w165449.v724479 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact w757714 k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem w887210 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : w624375 p U n) (x : X) (hx : x ∈ U)
    (h : w038340 c₁ c₂ x hx) :
    (∀ i : Fin n,
        (w470392 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.v724479 i))
          = (w634018 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.v724479 i)))
      ∧ (∀ a : k, (w470392 c₁ c₂ x hx h).hom (w202473 k p x a)
          = (w634018 c₁ c₂ x hx h).hom (w202473 k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (w634018 c₁ c₂ x hx h).hom a - (w470392 c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h))) := by
  have hfb : (w356004 c₁ c₂).base (w260349 c₁ c₂ x hx h) = x :=
    w289405 c₁ c₂ x hx h
  have w718680 : (w176115 c₁ c₂).base (w260349 c₁ c₂ x hx h) = x :=
    w980198 c₁ c₂ x hx h
  have e₁ : (⊤ : (w528753 c₁ c₂).Opens) ≤ (w356004 c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (w528753 c₁ c₂).Opens) ≤ (w176115 c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have w459039 : ∀ i : Fin n,
      (w470392 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.v724479 i))
        = (w634018 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.v724479 i)) := by
    intro i
    rw [w380756, w442777,
      w194482 (w356004 c₁ c₂) (w260349 c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.v724479 i),
      w194482 (w176115 c₁ c₂) (w260349 c₁ c₂ x hx h) x w718680 U hx ⊤
        trivial e₂ (c₂.v724479 i)]
    have hc₁ : c₁.v724479 i = U.topIso.hom.hom (c₁.w755589 i) := rfl
    have hc₂ : c₂.v724479 i = U.topIso.hom.hom (c₂.w755589 i) := rfl
    rw [hc₁, hc₂,
      w572993 U (w356004 c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.w755589 i),
      w572993 U (w176115 c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.w755589 i)]
    exact congrArg _ (w686039 c₁ c₂ i)
  have w931733 : ∀ a : k,
      (w470392 c₁ c₂ x hx h).hom (w202473 k p x a)
        = (w634018 c₁ c₂ x hx h).hom (w202473 k p x a) := by
    intro a
    rw [← w119671 k p U x hx a, w380756,
      w442777,
      w194482 (w356004 c₁ c₂) (w260349 c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (w966520 k p U a),
      w194482 (w176115 c₁ c₂) (w260349 c₁ c₂ x hx h) x w718680 U hx ⊤
        trivial e₂ (w966520 k p U a),
      w115742 k p (w356004 c₁ c₂) U ⊤ e₁ a,
      w115742 k p (w176115 c₁ c₂) U ⊤ e₂ a,
      w840506 c₁ c₂]
  refine ⟨w459039, w931733, ?_⟩
  have w536100 : w291724 c₁ c₂ x hx h ≫ w356004 c₁ c₂
      = w291724 c₁ c₂ x hx h ≫ w176115 c₁ c₂ := by
    show w291724 c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = w291724 c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [w683725, w324862]
  have hbf : (w291724 c₁ c₂ x hx h ≫ w356004 c₁ c₂).base
      (w403326 (w884290 U x hx)) = x := hfb
  have hbs : (w291724 c₁ c₂ x hx h ≫ w176115 c₁ c₂).base
      (w403326 (w884290 U x hx)) = x := w718680
  have w776953 := w967784 (w291724 c₁ c₂ x hx h ≫ w356004 c₁ c₂)
    (w291724 c₁ c₂ x hx h ≫ w176115 c₁ c₂) w536100
    (w403326 (w884290 U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (w884290 U x hx))).presheaf.stalk
        (w403326 (w884290 U x hx)),
      σ = (w291724 c₁ c₂ x hx h).stalkMap (w403326 (w884290 U x hx)) :=
    ⟨_, rfl⟩
  have w649778 : (w291724 c₁ c₂ x hx h ≫ w356004 c₁ c₂).stalkMap
        (w403326 (w884290 U x hx))
      = (w356004 c₁ c₂).stalkMap (w260349 c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have w694865 : (w291724 c₁ c₂ x hx h ≫ w176115 c₁ c₂).stalkMap
        (w403326 (w884290 U x hx))
      = (w176115 c₁ c₂).stalkMap (w260349 c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have w036682 : w470392 c₁ c₂ x hx h ≫ σ
      = w634018 c₁ c₂ x hx h ≫ σ := by
    rw [w380756, w442777, Category.assoc, Category.assoc,
      ← w649778, ← w694865]
    exact w776953
  intro a
  have hc := congrArg CommRingCat.Hom.hom w036682
  have h0 : σ.hom ((w470392 c₁ c₂ x hx h).hom a)
      = σ.hom ((w634018 c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine w932275 σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem w778968
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : w829169 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : w624375 p U n) (j : Fin n)
    (w721131 : ∀ i : Fin n, i ≠ j → c₁.v724479 i = c₂.v724479 i)
    (x : X) (hx : x ∈ U)
    (w970705 : c₁.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩)
    (w959408 : c₂.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (w528753 c₁ c₂)]
    (h : w038340 c₁ c₂ x hx) :
    w787969 (I.comap (w356004 c₁ c₂)) (w260349 c₁ c₂ x hx h) =
      w787969 (I.comap (w176115 c₁ c₂)) (w260349 c₁ c₂ x hx h) := by
  classical
  obtain ⟨w459039, w931733, w072418⟩ := w887210 k p c₁ c₂ x hx h
  have w477648 : ∀ a : ↥(X.presheaf.stalk x),
      (w470392 c₁ c₂ x hx h).hom a - (w634018 c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (w072418 a)
    rwa [neg_sub] at hneg
  have hfb : (w356004 c₁ c₂).base (w260349 c₁ c₂ x hx h) = x :=
    w289405 c₁ c₂ x hx h
  have w718680 : (w176115 c₁ c₂).base (w260349 c₁ c₂ x hx h) = x :=
    w980198 c₁ c₂ x hx h
  let w149085 : Algebra k ↥(X.presheaf.stalk x) := v053626 k p x
  have w115166 : IsNoetherianRing
      ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) := inferInstance
  let w151819 : Algebra ℚ ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((w202473 k (w356004 c₁ c₂ ≫ p) (w260349 c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : w054139 k p I m * w589244 k p I ≤ I := hinv
  have w354958 : w787969 (w054139 k p I m) x * w516337 k (w787969 I x)
      ≤ w787969 I x := by
    have h0 := w249284 hinv' x
    rw [w826513, w045301 k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.v724479 j)
      ∈ w787969 (w054139 k p I m) x :=
    w733985 (w054139 k p I m) x ⟨U, hU⟩ hx w970705
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.v724479 j)
      ∈ w787969 (w054139 k p I m) x :=
    w733985 (w054139 k p I m) x ⟨U, hU⟩ hx w959408
  have w392273 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.v724479 i) = (X.presheaf.germ U x hx).hom (c₂.v724479 i) :=
    fun i hi => congrArg _ (w721131 i hi)
  have h12 : Ideal.map (w470392 c₁ c₂ x hx h).hom (w787969 I x)
      ≤ Ideal.map (w634018 c₁ c₂ x hx h).hom (w787969 I x) := by
    have w713276 : ∀ i : Fin n, i ≠ j →
        (w634018 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.v724479 i))
          = (w470392 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.v724479 i)) := by
      intro i hi
      rw [w392273 i hi, ← w459039 i, w392273 i hi]
    have hj' : (w634018 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.v724479 j))
        + (w634018 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.v724479 j)
              - (X.presheaf.germ U x hx).hom (c₁.v724479 j))
        = (w470392 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.v724479 j)) := by
      rw [map_sub, w459039 j]
      ring
    have hβ : (w634018 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.v724479 j)
          - (X.presheaf.germ U x hx).hom (c₁.v724479 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) :=
      w350944 (w176115 c₁ c₂) (w260349 c₁ c₂ x hx h) x
        w718680 (Submodule.sub_mem _ hg₂ hg₁)
    exact (w284600 k p hU c₁ j x hx (fun _ => rfl)
      (w634018 c₁ c₂ x hx h).hom (w470392 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.v724479 j) - (X.presheaf.germ U x hx).hom (c₁.v724479 j))
      w072418 hβ (fun a => (w931733 a).symm) w713276 hj').1
      (w787969 (w054139 k p I m) x) (w787969 I x)
      (Submodule.sub_mem _ hM₂ hM₁) w354958
  have h21 : Ideal.map (w634018 c₁ c₂ x hx h).hom (w787969 I x)
      ≤ Ideal.map (w470392 c₁ c₂ x hx h).hom (w787969 I x) := by
    have w713276 : ∀ i : Fin n, i ≠ j →
        (w470392 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.v724479 i))
          = (w634018 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.v724479 i)) := by
      intro i hi
      rw [← w392273 i hi, w459039 i, w392273 i hi]
    have hj' : (w470392 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.v724479 j))
        + (w470392 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.v724479 j)
              - (X.presheaf.germ U x hx).hom (c₂.v724479 j))
        = (w634018 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.v724479 j)) := by
      rw [map_sub, ← w459039 j]
      ring
    have hβ : (w470392 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.v724479 j)
          - (X.presheaf.germ U x hx).hom (c₂.v724479 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) :=
      w350944 (w356004 c₁ c₂) (w260349 c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (w284600 k p hU c₂ j x hx (fun _ => rfl)
      (w470392 c₁ c₂ x hx h).hom (w634018 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.v724479 j) - (X.presheaf.germ U x hx).hom (c₂.v724479 j))
      w477648 hβ w931733 w713276 hj').1
      (w787969 (w054139 k p I m) x) (w787969 I x)
      (Submodule.sub_mem _ hM₁ hM₂) w354958
  have key : Ideal.map (w470392 c₁ c₂ x hx h).hom (w787969 I x)
      = Ideal.map (w634018 c₁ c₂ x hx h).hom (w787969 I x) :=
    le_antisymm h12 h21
  rw [w653483, w653483,
    w314623 (w356004 c₁ c₂) I (w260349 c₁ c₂ x hx h) x hfb,
    w314623 (w176115 c₁ c₂) I (w260349 c₁ c₂ x hx h) x w718680]
  exact key

private theorem w764203 {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem w036806 {X Y Z : Scheme.{u}} (w124524 : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : w124524.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ w124524.stalkMap z)
    (w441061 : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ w124524 ≫ f = Z.fromSpecStalk z ≫ w124524 ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have w180757 : f.stalkMap (w124524.base z) ≫ w124524.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (w124524.base z) ≫ w124524.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := w441061 a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := w764203 (X := X) z hg.symm
    (f.stalkMap (w124524.base z) ≫ w124524.stalkMap z) (g.stalkMap (w124524.base z) ≫ w124524.stalkMap z) w180757
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ w124524 ≫ u
      = Spec.map (u.stalkMap (w124524.base z) ≫ w124524.stalkMap z)
        ≫ X.fromSpecStalk (u.base (w124524.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk w124524 (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := w124524.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem w423465 {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have w441061 : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [w441061]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem w224146 {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (w951878 : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [w194482 f w x hf U hxU V hwV w951878 s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [w194482 (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V w951878).hom s)]
  have h3 : (f.appLE U V w951878).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.w395327 M f ⟨U, hU⟩ ⟨V, hV⟩ w951878 hs
  rw [w423465 (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem w301446
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : w624375 p U n) (j : Fin n)
    (w721131 : ∀ i : Fin n, i ≠ j → c₁.v724479 i = c₂.v724479 i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (w528753 c₁ c₂)]
    (h : w038340 c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((w470392 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.v724479 j))) = 0)
    (hv₂ : ρ.hom ((w470392 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.v724479 j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((w470392 c₁ c₂ x hx h).hom a)
        = ρ.hom ((w634018 c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨w459039, w931733, w072418⟩ := w887210 k p c₁ c₂ x hx h
  have w477648 : ∀ a : ↥(X.presheaf.stalk x),
      (w470392 c₁ c₂ x hx h).hom a - (w634018 c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (w072418 a)
    rwa [neg_sub] at hneg
  have hfb : (w356004 c₁ c₂).base (w260349 c₁ c₂ x hx h) = x :=
    w289405 c₁ c₂ x hx h
  have w392273 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.v724479 i) = (X.presheaf.germ U x hx).hom (c₂.v724479 i) :=
    fun i hi => congrArg _ (w721131 i hi)
  let w149085 : Algebra k ↥(X.presheaf.stalk x) := v053626 k p x
  have w115166 : IsNoetherianRing
      ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) := inferInstance
  let w151819 : Algebra ℚ ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((w202473 k (w356004 c₁ c₂ ≫ p) (w260349 c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have w713276 : ∀ i : Fin n, i ≠ j →
      (w470392 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.v724479 i))
        = (w634018 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.v724479 i)) := by
    intro i hi
    rw [← w392273 i hi, w459039 i, w392273 i hi]
  have hj' : (w470392 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.v724479 j))
      + (w470392 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.v724479 j)
            - (X.presheaf.germ U x hx).hom (c₂.v724479 j))
      = (w634018 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.v724479 j)) := by
    rw [map_sub, ← w459039 j]
    ring
  have hβ : (w470392 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.v724479 j)
        - (X.presheaf.germ U x hx).hom (c₂.v724479 j))
      ∈ IsLocalRing.maximalIdeal
          ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ x hx h)) :=
    w350944 (w356004 c₁ c₂) (w260349 c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have w577920 : (w470392 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.v724479 j)
        - (X.presheaf.germ U x hx).hom (c₂.v724479 j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (w284600 k p hU c₂ j x hx (fun _ => rfl)
    (w470392 c₁ c₂ x hx h).hom (w634018 c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.v724479 j) - (X.presheaf.germ U x hx).hom (c₂.v724479 j))
    w477648 hβ w931733 w713276 hj').2 (RingHom.ker ρ.hom) w577920
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem w099135
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (w446951 : w829169 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : w624375 p U n) (j : Fin n)
    (w721131 : ∀ i : Fin n, i ≠ j → c₁.v724479 i = c₂.v724479 i)
    (x : X) (hx : x ∈ U)
    (w970705 : c₁.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩)
    (w959408 : c₂.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (w890911 : x ∈ (w054139 k p I m).support)
    [IsLocallyNoetherian (w528753 c₁ c₂)]
    [IsLocallyNoetherian ((w054139 k p I m).comap (w356004 c₁ c₂)).subscheme]
    (h : w038340 c₁ c₂ x hx)
    (z : ↥(((w054139 k p I m).comap (w356004 c₁ c₂)).subscheme))
    (hz : ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι.base z =
      w260349 c₁ c₂ x hx h) :
    (((w054139 k p I m).comap (w356004 c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ≫
          w356004 c₁ c₂ =
      (((w054139 k p I m).comap (w356004 c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ≫
          w176115 c₁ c₂ := by
  classical
  obtain ⟨V₀, w457834, w846249⟩ :=
    AlgebraicGeometry.Scheme.w907608 (w260349 c₁ c₂ x hx h)
  have w822086 : w260349 c₁ c₂ x hx h ∈ (w356004 c₁ c₂) ⁻¹ᵁ U := by
    show (w356004 c₁ c₂).base (w260349 c₁ c₂ x hx h) ∈ U
    rw [w289405 c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, w669565, hwt⟩ := w846249.exists_basicOpen_le
    (V := (V₀ ⊓ ((w356004 c₁ c₂) ⁻¹ᵁ U) : (w528753 c₁ c₂).Opens))
    ⟨w260349 c₁ c₂ x hx h, ⟨w457834, w822086⟩⟩ w457834
  have w440107 : IsAffineOpen ((w528753 c₁ c₂).basicOpen t) := w846249.basicOpen t
  have w525143 : ((w528753 c₁ c₂).basicOpen t) ≤ (w356004 c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (w669565 hy).2
  refine w036806
    ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι
    (w356004 c₁ c₂) (w176115 c₁ c₂) z (w260349 c₁ c₂ x hx h) hz x
    (w289405 c₁ c₂ x hx h) (w980198 c₁ c₂ x hx h)
    (w470392 c₁ c₂ x hx h) (w634018 c₁ c₂ x hx h)
    (w380756 c₁ c₂ x hx h) (w442777 c₁ c₂ x hx h) _ rfl ?_
  refine w301446 k p hU c₁ c₂ j w721131 x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact w224146 (w356004 c₁ c₂) (w054139 k p I m) z
      (w260349 c₁ c₂ x hx h) hz x (w289405 c₁ c₂ x hx h) U hU hx
      ((w528753 c₁ c₂).basicOpen t) w440107 hwt w525143 (c₁.v724479 j) w970705
  · exact w224146 (w356004 c₁ c₂) (w054139 k p I m) z
      (w260349 c₁ c₂ x hx h) hz x (w289405 c₁ c₂ x hx h) U hU hx
      ((w528753 c₁ c₂).basicOpen t) w440107 hwt w525143 (c₂.v724479 j) w959408

private theorem v287899 {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, w136205⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext w136205⟩

private theorem w131340 {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem w059737
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : w829169 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : w624375 p U n) (j : Fin n)
    (w721131 : ∀ i : Fin n, i ≠ j → c₁.v724479 i = c₂.v724479 i)
    (x : X) (hx : x ∈ U)
    (w970705 : c₁.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩)
    (w959408 : c₂.v724479 j ∈ (w054139 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.v724479 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (w054139 k p I m).support)
    [IsLocallyNoetherian (w528753 c₁ c₂)]
    [IsLocallyNoetherian ((w054139 k p I m).comap (w356004 c₁ c₂)).subscheme] :
    ∃ h : w038340 c₁ c₂ x hx,
      ∃ W : (w528753 c₁ c₂).Opens, w260349 c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(w528753 c₁ c₂), y ∈ W →
            w787969 (I.comap (w356004 c₁ c₂)) y =
              w787969 (I.comap (w176115 c₁ c₂)) y) ∧
        w360251 (I.comap (w356004 c₁ c₂)) W =
          w360251 (I.comap (w176115 c₁ c₂)) W ∧
        ((((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ≫
                w356004 c₁ c₂ =
            (((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ≫
                w176115 c₁ c₂) ∧
        ((c₁.w230504 {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.w230504 {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.w230504 S = c₂.w230504 S := by
  classical
  have w763468 : w038340 c₁ c₂ x hx :=
    w738967 c₁ c₂ j x hx w721131 hg₁ hg₂
  have hst : w787969 (I.comap (w356004 c₁ c₂)) (w260349 c₁ c₂ x hx w763468) =
      w787969 (I.comap (w176115 c₁ c₂)) (w260349 c₁ c₂ x hx w763468) :=
    w778968 k p I hm hinv hU c₁ c₂ j w721131 x hx w970705 w959408 hg₁ hg₂
      w763468
  obtain ⟨W₁, w869618, hW₁⟩ :=
    w621212 (I.comap (w356004 c₁ c₂)) (I.comap (w176115 c₁ c₂))
      (w260349 c₁ c₂ x hx w763468) hst
  have w972619 : w260349 c₁ c₂ x hx w763468 ∈
      ((w054139 k p I m).comap (w356004 c₁ c₂)).support := by
    have hz : (w356004 c₁ c₂).base (w260349 c₁ c₂ x hx w763468) ∈
        (w054139 k p I m).support := by
      rw [w289405 c₁ c₂ x hx w763468]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : w260349 c₁ c₂ x hx w763468 ∈
      Set.range (((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact w972619
  obtain ⟨z, hz⟩ := hrange
  have w536100 := w099135 k p I hm hinv hU c₁ c₂ j w721131 x hx
    w970705 w959408 hg₁ hg₂ hsupp w763468 z hz
  obtain ⟨W', w555481, hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ≫ w356004 c₁ c₂)
      (((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ≫ w176115 c₁ c₂)
      w536100
  obtain ⟨V, hV⟩ :=
    v287899 ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι W'
  have w866800 : w260349 c₁ c₂ x hx w763468 ∈ V := by
    have h1 : z ∈ ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact w555481
    have h2 : ((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have w180757 : ∀ y : ↥(w528753 c₁ c₂), y ∈ W₁ ⊓ V →
      w787969 (I.comap (w356004 c₁ c₂)) y =
        w787969 (I.comap (w176115 c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((w054139 k p I m).comap (w356004 c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨w763468, W₁ ⊓ V, ⟨w869618, w866800⟩, w180757,
    w501782 _ _ (W₁ ⊓ V) w180757,
    w131340 hle hW',
    w691543 c₁ c₂ {j},
    fun S hS => w056102 hU c₁ c₂ S (by
      intro i hi
      refine w721131 i ?_
      rintro rfl
      exact hS hi)⟩

end w947660
