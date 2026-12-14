import Mathlib
import R.M92452
import R.M25534
import R.M08729
import R.M59985
import R.M97060
import R.M88821
import R.M24582
import R.M30912
import R.M40628
import R.M04974
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w249213 (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of k) ⟶ w776099 k (ULift.{u, 0} (Fin m)) :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k))) (fun _ => 0)

@[simp]
theorem w834678 (k : Type u) [Field k] (m : ℕ) :
    w249213 k m ≫ w643991 k (ULift.{u, 0} (Fin m)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold w249213
  simp

@[simp]
theorem w766480 (k : Type u) [Field k] (m : ℕ) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    w249213 k m ≫ w643991 k (ULift.{u, 0} (Fin m)) ≫ g = g := by
  rw [← Category.assoc, w834678, Category.id_comp]

theorem w248815 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    w317148 (w249213 k m) i = 0 := by
  simp [w817222, w249213]

@[simp]
theorem w879003 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w249213 k m)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) = 0 := by
  simp [w249213]

theorem w075869 (k : Type u) [Field k] (m : ℕ)
    (f : Spec (CommRingCat.of k) ⟶ w776099 k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ w643991 k (ULift.{u, 0} (Fin m)) = 𝟙 (Spec (CommRingCat.of k)))
    (w721131 : ∀ i : ULift.{u, 0} (Fin m), w317148 f i = 0) :
    f = w249213 k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · simpa only [w249213, AffineSpace.homOfVector_over] using hf
  · intro i
    simpa only [w249213, AffineSpace.homOfVector_appTop_coord, w817222]
      using w721131 i

theorem w150560 (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (w249213 k m) := by
  have hsurj : Function.Surjective
      (ConcreteCategory.hom (Scheme.Hom.appTop (w249213 k m))) := by
    intro x
    refine ⟨(ConcreteCategory.hom
        (Scheme.Hom.appTop (w643991 k (ULift.{u, 0} (Fin m))))) x, ?_⟩
    have h1 : Scheme.Hom.appTop (w643991 k (ULift.{u, 0} (Fin m))) ≫
        Scheme.Hom.appTop (w249213 k m) =
        Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by
      rw [← Scheme.Hom.comp_appTop, w834678]
    have h2 : (ConcreteCategory.hom (Scheme.Hom.appTop (w249213 k m)))
        ((ConcreteCategory.hom
          (Scheme.Hom.appTop (w643991 k (ULift.{u, 0} (Fin m))))) x) =
        (ConcreteCategory.hom
          (Scheme.Hom.appTop (w643991 k (ULift.{u, 0} (Fin m))) ≫
            Scheme.Hom.appTop (w249213 k m))) x := by
      simp
    rw [h2, h1]
    simp
  apply IsClosedImmersion.of_surjective_of_isAffine
  exact hsurj

instance w300512 (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (w249213 k m) :=
  w150560 k m

private theorem w388911 (X : Scheme.{u}) :
    Scheme.Hom.appTop (𝟙 X) = 𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
  simp [Scheme.Hom.appTop]

private theorem w971429 {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    CommRingCat.Hom.hom (Scheme.Hom.appTop e.hom)
        (CommRingCat.Hom.hom (Scheme.Hom.appTop e.inv) x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom =
      𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, w388911]
  have h2 := congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  simpa using h2

private theorem w779824 (k : Type u) [Field k] :
    Nontrivial ↑((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op ⊤)) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h3 := congrArg (fun z => CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom z) h
  simp only [map_one, map_zero] at h3
  have h4 : (1 : k) = 0 := h3
  exact one_ne_zero h4

private def w506893 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u, 0} (Fin m)) k →+*
      ↑((w776099 k (ULift.{u, 0} (Fin m))).presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom))
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv)

private theorem w107828 (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u, 0} (Fin m)) k) :
    w506893 k m x =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom)
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv x) := rfl

private theorem w010164 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    w506893 k m (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hX : CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv)
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv (MvPolynomial.X i) := by
    exact AffineSpace.SpecIso_inv_appTop_coord ..
  rw [w107828, ← hX]
  exact w971429 _ _

private theorem w655058 (k : Type u) [Field k] (m : ℕ) :
    Function.Surjective (w506893 k m) := by
  intro x
  refine ⟨CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x), ?_⟩
  have hinv : CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop
          (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x)) =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x := by
    exact CommRingCat.inv_hom_apply ..
  rw [w107828, hinv, w971429]

private theorem w668208 {σ : Type u} {A : Type u} [CommRing A]
    (p : MvPolynomial σ A) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  · rename_i q r hq hr
    have w081924 : q + r - MvPolynomial.C (MvPolynomial.constantCoeff (q + r)) =
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) +
          (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
      simp only [map_add]
      ring
    rw [w081924]
    exact Ideal.add_mem _ hq hr
  · rename_i q i hq
    have hmul : q * MvPolynomial.X i -
        MvPolynomial.C (MvPolynomial.constantCoeff (q * MvPolynomial.X i)) =
        q * MvPolynomial.X i := by
      simp
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem w467545 {σ : Type u} {K : Type u} [Field K] {T : Type u}
    [CommRing T] [Nontrivial T] (g : MvPolynomial σ K →+* T)
    (hg : ∀ i, g (MvPolynomial.X i) = 0) :
    RingHom.ker g = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  have w477261 : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simpa [RingHom.mem_ker] using hg i
  refine le_antisymm ?_ w477261
  intro p hp
  have hsub := w668208 (σ := σ) (A := K) p
  have h1 : g (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 :=
    RingHom.mem_ker.mp (w477261 hsub)
  have hp0 : g p = 0 := RingHom.mem_ker.mp hp
  have h0 : g (MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 := by
    rw [map_sub, hp0, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc : MvPolynomial.constantCoeff p = 0 := by
    have hinj : Function.Injective (g.comp (MvPolynomial.C : K →+* MvPolynomial σ K)) :=
      RingHom.injective _
    apply hinj
    simpa using h0
  have hpe : p = p - MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    rw [hc, map_zero, sub_zero]
  rw [hpe]
  exact hsub

private theorem w345937 {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (ψ : A →+* B) (hsurj : Function.Surjective ψ) (g : B →+* C) (s : Set A)
    (h : RingHom.ker (g.comp ψ) = Ideal.span s) :
    RingHom.ker g = Ideal.span (ψ '' s) := by
  have h1 : Ideal.comap ψ (RingHom.ker g) = Ideal.span s := by
    rw [← h]
    ext x
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have h2 : Ideal.map ψ (Ideal.comap ψ (RingHom.ker g)) = RingHom.ker g :=
    Ideal.map_comap_of_surjective ψ hsurj _
  rw [← h2, h1, Ideal.map_span]

private theorem w262028 (k : Type u) [Field k] (m : ℕ) :
    RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop (w249213 k m))) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) := by
  have := w779824 k
  have hcomp : RingHom.ker
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (w249213 k m))).comp
        (w506893 k m)) =
      Ideal.span (Set.range
        (MvPolynomial.X : ULift.{u, 0} (Fin m) → MvPolynomial (ULift.{u, 0} (Fin m)) k)) := by
    refine w467545 _ ?_
    intro i
    rw [RingHom.comp_apply, w010164 k m i]
    exact w879003 k m i
  have main := w345937 (w506893 k m)
    (w655058 k m)
    (CommRingCat.Hom.hom (Scheme.Hom.appTop (w249213 k m))) _ hcomp
  rw [main]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j.down, (w010164 k m j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X (ULift.up.{u, 0} i), Set.mem_range_self _,
      w010164 k m (ULift.up.{u, 0} i)⟩

theorem w610033 (k : Type u) [Field k] (m : ℕ) :
    Scheme.Hom.ker (w249213 k m) = w774289 k m Finset.univ := by
  have : QuasiCompact (w249213 k m) := inferInstance
  have w441061 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app (w249213 k m) ⊤)) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) :=
    w262028 k m
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [w583822]
  simpa using w441061

private theorem w045799 {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {n : Type u} (f : Y ⟶ Z) (g : Z ⟶ w776099 k n) (i : n) :
    w317148 (f ≫ g) i =
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (w317148 g i) := by
  rw [w817222, w817222, Scheme.Hom.comp_appTop]
  rfl

@[simp]
theorem w636731 (k : Type u) [Field k] (n m : ℕ) :
    w918657 k n m ≫ w211490 k n m = 𝟙 (w776099 k (ULift.{u, 0} (Fin n))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, w999847, w167544, Category.id_comp]
  · rintro ⟨a⟩
    have h : w317148 (w918657 k n m ≫ w211490 k n m) (ULift.up.{u, 0} a) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) := by
      rw [w045799, w817222 (w211490 k n m),
        w559452, ← w817222, w819400]
    rw [← w817222, h]
    simp

@[simp]
theorem w651916 (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : w776099 k (ULift.{u, 0} (Fin n)) ⟶ Z) :
    w918657 k n m ≫ w211490 k n m ≫ g = g := by
  rw [← Category.assoc, w636731, Category.id_comp]

@[simp]
theorem w201790 (k : Type u) [Field k] (n m : ℕ) :
    w288343 k n m ≫ w458970 k n m = 𝟙 (w776099 k (ULift.{u, 0} (Fin m))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, w301104, w565641, Category.id_comp]
  · rintro ⟨b⟩
    have h : w317148 (w288343 k n m ≫ w458970 k n m) (ULift.up.{u, 0} b) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) := by
      rw [w045799, w817222 (w458970 k n m),
        w881114, ← w817222, w957115]
    rw [← w817222, h]
    simp

@[simp]
theorem w819524 (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : w776099 k (ULift.{u, 0} (Fin m)) ⟶ Z) :
    w288343 k n m ≫ w458970 k n m ≫ g = g := by
  rw [← Category.assoc, w201790, Category.id_comp]

theorem w621087 (k : Type u) [Field k] (n m : ℕ) :
    w918657 k n m ≫ w458970 k n m =
      w643991 k (ULift.{u, 0} (Fin n)) ≫ w249213 k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, w301104, w167544, Category.assoc,
      w834678, Category.comp_id]
  · rintro ⟨b⟩
    have h : w317148 (w918657 k n m ≫ w458970 k n m) (ULift.up.{u, 0} b) = 0 := by
      rw [w045799, w817222 (w458970 k n m),
        w881114, ← w817222, w930754]
    have h2 : w317148
        (w643991 k (ULift.{u, 0} (Fin n)) ≫ w249213 k m)
        (ULift.up.{u, 0} b) = 0 := by
      rw [w045799, w248815, map_zero]
    rw [← w817222, ← w817222, h, h2]

theorem w507321 (k : Type u) [Field k] (n m : ℕ) :
    w288343 k n m ≫ w211490 k n m =
      w643991 k (ULift.{u, 0} (Fin m)) ≫ w249213 k n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, w999847, w565641, Category.assoc,
      w834678, Category.comp_id]
  · rintro ⟨a⟩
    have h : w317148 (w288343 k n m ≫ w211490 k n m) (ULift.up.{u, 0} a) = 0 := by
      rw [w045799, w817222 (w211490 k n m),
        w559452, ← w817222, w327528]
    have h2 : w317148 (w643991 k (ULift.{u, 0} (Fin m)) ≫
        w249213 k n) (ULift.up.{u, 0} a) = 0 := by
      rw [w045799, w248815]
      simp
    rw [← w817222, ← w817222, h, h2]

theorem w260005 (w387345 : w650846.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (w918657 k n m) =
      (Scheme.Hom.ker (w249213 k m)).comap (w458970 k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (w458970 k n m) := w463430 w387345 k n m
  have w947021 : AlgebraicGeometry.Flat (w458970 k n m) := inferInstance
  have w619423 : IsPullback (w643991 k (ULift.{u, 0} (Fin n)))
      (w918657 k n m ≫ w211490 k n m)
      (w249213 k m ≫ w643991 k (ULift.{u, 0} (Fin m)))
      (w643991 k (ULift.{u, 0} (Fin n))) := by
    rw [w636731, w834678]
    exact IsPullback.id_vert _
  have hsq : IsPullback (w643991 k (ULift.{u, 0} (Fin n))) (w918657 k n m)
      (w249213 k m) (w458970 k n m) :=
    IsPullback.of_bot w619423 (w621087 k n m).symm
      (w525690 k n m).flip
  have : QuasiCompact (w249213 k m) := inferInstance
  have : QuasiCompact (w918657 k n m) := w836150 hsq
  exact w900051 hsq

private theorem w771143 (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (w643991 k (ULift.{u, 0} (Fin m))) (w288343 k n m)
      (w249213 k n) (w211490 k n m) := by
  have h0 : IsPullback (𝟙 (w776099 k (ULift.{u, 0} (Fin m))))
      (w643991 k (ULift.{u, 0} (Fin m)))
      (w643991 k (ULift.{u, 0} (Fin m)))
      (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have s : IsPullback (w643991 k (ULift.{u, 0} (Fin m)))
      (w288343 k n m ≫ w458970 k n m)
      (w249213 k n ≫ w643991 k (ULift.{u, 0} (Fin n)))
      (w643991 k (ULift.{u, 0} (Fin m))) := by
    rw [w201790, w834678]
    exact h0.flip
  exact IsPullback.of_bot s (w507321 k n m).symm
    (w525690 k n m)

theorem w833279 (w387345 : w650846.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (w288343 k n m) =
      (Scheme.Hom.ker (w249213 k n)).comap (w211490 k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (w211490 k n m) := w918795 w387345 k n m
  have w947021 : AlgebraicGeometry.Flat (w211490 k n m) := inferInstance
  have w094685 : AlgebraicGeometry.QuasiCompact (w249213 k n) := inferInstance
  have w423175 : AlgebraicGeometry.QuasiCompact (w288343 k n m) := inferInstance
  exact w900051 (w771143 k n m)

theorem w333429 (w387345 : w650846.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    w368123 (w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (w918657 k n m) m := by
  have w217862 : AlgebraicGeometry.Smooth (w458970 k n m) := w463430 w387345 k n m
  intro x
  refine ⟨⊤, ?_, (⊤ : (w776099 k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      w458970 k n m, ?_, ?_, ?_⟩
  · trivial
  · infer_instance
  · rw [Category.assoc, w301104]
  · rw [w830706, w260005 w387345, w610033,
      Scheme.IdealSheafData.comap_comp]

theorem w745427 (w387345 : w650846.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    w368123 (w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (w288343 k n m) n := by
  have hsmooth : AlgebraicGeometry.Smooth (w211490 k n m) := w918795 w387345 k n m
  intro x
  refine ⟨⊤, by simp, (⊤ : (w776099 k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      w211490 k n m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, w999847]
  · rw [w830706, w833279 w387345 k n m, w610033 k n]
    simp [Scheme.IdealSheafData.comap_comp]

end w947660

end
