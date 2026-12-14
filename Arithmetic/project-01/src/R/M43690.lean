import Mathlib
import R.M97060
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

abbrev w724202 (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def w624375.w755589 (c : w624375 q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (w724202 k m j)

end Coord

def w884290 {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def w403326 {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev w528753 (c₁ c₂ : w624375 q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev w356004 (c₁ c₂ : w624375 q V n) : w528753 c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev w176115 (c₁ c₂ : w624375 q V n) : w528753 c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem w199982 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.w790410
  infer_instance

instance w162282 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  w199982 c₁ c₂

theorem w234510 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.w790410
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.w790410
  exact inferInstance

instance w506613 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  w234510 c₁ c₂

private theorem v418863 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem w076625 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (w356004 c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    w199982 c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact v418863 _ _ h₁ h₂

instance w877584 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (w356004 c₁ c₂) :=
  w076625 c₁ c₂

theorem w883217 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (w176115 c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    w234510 c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact v418863 _ _ h₁ h₂

instance w845393 (c₁ c₂ : w624375 q V n) :
    AlgebraicGeometry.Etale (w176115 c₁ c₂) :=
  w883217 c₁ c₂

theorem w299181 (c₁ c₂ : w624375 q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem w711238 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem w686039 (c₁ c₂ : w624375 q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.w755589 j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.w755589 j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (w724202 k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (w724202 k n j) := by
    rw [pullback.condition]
  rw [w711238, w711238] at h
  exact h

theorem w840506 (c₁ c₂ : w624375 q V n) :
    w356004 c₁ c₂ ≫ q = w176115 c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ w382548 k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ w382548 k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.w876678, c₂.w876678] at h
  simpa only [Category.assoc] using h

theorem w691543 (c₁ c₂ : w624375 q V n) (S : Finset (Fin n)) :
    (c₁.w230504 S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.w230504 S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.w165618 S, c₂.w165618 S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev w038340 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ c₂.map

def w291724 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (w884290 V p hp)) ⟶ w528753 c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (w884290 V p hp))
    (V.toScheme.fromSpecResidueField (w884290 V p hp)) h

@[simp] theorem w164937 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    w291724 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (w884290 V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem w736133 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    w291724 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (w884290 V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem w683725 {W : Scheme.{u}} (c₁ c₂ : w624375 q V n) (p : ↥P)
    (hp : p ∈ V) (h : w038340 c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    w291724 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ g := by
  rw [← Category.assoc, w164937]

@[simp] theorem w324862 {W : Scheme.{u}} (c₁ c₂ : w624375 q V n) (p : ↥P)
    (hp : p ∈ V) (h : w038340 c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    w291724 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ g := by
  rw [← Category.assoc, w736133]

def w260349 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) : ↥(w528753 c₁ c₂) :=
  (w291724 c₁ c₂ p hp h).base (w403326 (w884290 V p hp))

theorem w289405 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    (w356004 c₁ c₂).base (w260349 c₁ c₂ p hp h) = p := by
  have w596599 : (V.toScheme.fromSpecResidueField (w884290 V p hp)).base
      (w403326 (w884290 V p hp)) = w884290 V p hp := by
    simp
  have e : (w291724 c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (w403326 (w884290 V p hp)) = w884290 V p hp := by
    rw [w164937]
    exact w596599
  have key : (pullback.fst c₁.map c₂.map).base (w260349 c₁ c₂ p hp h)
      = w884290 V p hp := e
  have w362322 : V.ι.base ((pullback.fst c₁.map c₂.map).base (w260349 c₁ c₂ p hp h))
      = V.ι.base (w884290 V p hp) := by rw [key]
  exact w362322

private theorem w252935 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem w980198 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    (w176115 c₁ c₂).base (w260349 c₁ c₂ p hp h) = p := by
  have key := w324862 c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (w884290 V p hp)).base
      (w403326 (w884290 V p hp)) = w884290 V p hp := by
    simp
  have e2 : V.ι.base (w884290 V p hp) = p := rfl
  have hA := w252935 (w291724 c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (w403326 (w884290 V p hp))
  have hB := w252935
      (V.toScheme.fromSpecResidueField (w884290 V p hp)) V.ι
      (w403326 (w884290 V p hp))
  have h3 : (w291724 c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (w403326 (w884290 V p hp))
      = (V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ V.ι).base
        (w403326 (w884290 V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem w222422 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ w528753 c₁ c₂) (y : ↥(Spec K)),
        f.base y = w260349 c₁ c₂ p hp h ∧
          f ≫ w356004 c₁ c₂ = f ≫ w176115 c₁ c₂ := by
  refine ⟨V.toScheme.residueField (w884290 V p hp), Field.toIsField _,
    w291724 c₁ c₂ p hp h, w403326 (w884290 V p hp), rfl, ?_⟩
  show w291724 c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      w291724 c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [w683725, w324862]

private theorem w497813 {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ w517865 K m)
    (h₁ : f ≫ w382548 K m = g ≫ w382548 K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem w737262 {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem w722053 {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra w713276
  have w183632 : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply w713276
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr w183632
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem w448404 {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    w737262 hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (w403326 x) = x := by simp
  have w001974 : w403326 x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : w403326 x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (w403326 x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have w247376 : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply w001974
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (w403326 x) (by trivial)).hom
  exact w722053 x _ w247376

theorem w817230 (c₁ c₂ : w624375 q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (w884290 V p hp) (by trivial)).hom
          (c₁.w755589 j - c₂.w755589 j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (w884290 V p hp))) :
    w038340 c₁ c₂ p hp := by
  have w257393 : (V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ c₁.map) ≫
        w382548 k n =
      (V.toScheme.fromSpecResidueField (w884290 V p hp) ≫ c₂.map) ≫
        w382548 k n := by
    rw [Category.assoc, Category.assoc, c₁.w876678, c₂.w876678]
  refine w497813 _ _ w257393 ?_
  rintro ⟨j⟩
  have h0 := w448404 (w884290 V p hp) (by trivial)
    (c₁.w755589 j - c₂.w755589 j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [w711238, w711238]
  exact h0

end Pair

theorem w483188 {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (hsub : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J) :
    Ideal.map φ J ≤ Ideal.map ψ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have h1 : φ a - ψ a ∈ Ideal.map ψ J := hsub a ha
  have h2 : ψ a ∈ Ideal.map ψ J := Ideal.mem_map_of_mem ψ ha
  have h3 : (φ a - ψ a) + ψ a ∈ Ideal.map ψ J := Ideal.add_mem _ h1 h2
  simpa using h3

theorem w072748 {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (w483188 φ ψ J h₁) (w483188 ψ φ J h₂)

section w775887

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def w470392 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (w289405 c₁ c₂ p hp h).symm) ≫
    (w356004 c₁ c₂).stalkMap (w260349 c₁ c₂ p hp h)

def w634018 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (w980198 c₁ c₂ p hp h).symm) ≫
    (w176115 c₁ c₂).stalkMap (w260349 c₁ c₂ p hp h)

theorem w380756 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    w470392 c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (w289405 c₁ c₂ p hp h).symm) ≫
        (w356004 c₁ c₂).stalkMap (w260349 c₁ c₂ p hp h) := rfl

theorem w442777 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) :
    w634018 c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (w980198 c₁ c₂ p hp h).symm) ≫
        (w176115 c₁ c₂).stalkMap (w260349 c₁ c₂ p hp h) := rfl

theorem w944388 (c₁ c₂ : w624375 q V n) (p : ↥P) (hp : p ∈ V)
    (h : w038340 c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (w470392 c₁ c₂ p hp h).hom a
        - (w634018 c₁ c₂ p hp h).hom a
        ∈ Ideal.map (w634018 c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (w634018 c₁ c₂ p hp h).hom a
        - (w470392 c₁ c₂ p hp h).hom a
        ∈ Ideal.map (w470392 c₁ c₂ p hp h).hom J) :
    Ideal.map (w470392 c₁ c₂ p hp h).hom J
      = Ideal.map (w634018 c₁ c₂ p hp h).hom J :=
  w072748 _ _ J h₁ h₂

theorem w318120 (c₁ c₂ : w624375 q V n) (p : ↥P)
    (hp : p ∈ V) (h : w038340 c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((w528753 c₁ c₂).presheaf.stalk (w260349 c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (w470392 c₁ c₂ p hp h).hom a
        - (w634018 c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (w634018 c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (w470392 c₁ c₂ p hp h).hom J) :
    Ideal.map (w470392 c₁ c₂ p hp h).hom J
      = Ideal.map (w634018 c₁ c₂ p hp h).hom J := by
  refine w944388 c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((w470392 c₁ c₂ p hp h).hom a
      - (w634018 c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end w775887

end w947660
