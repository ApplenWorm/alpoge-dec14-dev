import Mathlib
import R.M92452
import R.M25534
import R.M08729
import R.M11258
import R.M24582
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w185053 (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(w776099 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((w211490 k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem w797958 (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    w185053 k M n (MvPolynomial.C t) = (w211490 k M n).appTop t := by
  simp [w185053]

@[simp]
theorem w761857 (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    w185053 k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [w185053]

private theorem w164807 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem w345223 (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem w163713 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (w191004 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ w776099 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ w643991 k (ULift.{u} (Fin M)) = w191004)
    (p : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    (w634969 k A w191004 M e σ n b).appTop (w185053 k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (w634969 k A w191004 M e σ n b).appTop ((w211490 k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← w164807, w930075 k A w191004 M e σ n b he,
          w164807, w153529]
      rw [w797958, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, w761857, hp,
        w162016, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem w158145 {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem w608731 {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem w679819 {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def w437722 (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤))

private def w865023 (k : Type u) [Field k] (M n : ℕ) :
    Γ(w776099 k (ULift.{u} (Fin M)), ⊤) ⟶ w437722 k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤))

private theorem w803065 (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    w865023 k M n t = MvPolynomial.C t := rfl

private def w473469 (k : Type u) [Field k] (M n : ℕ) : Fin n → w437722 k M n :=
  fun i => MvPolynomial.X i

private def w430725 (k : Type u) [Field k] (M n : ℕ) :
    Spec (w437722 k M n) ⟶ w776099 k (ULift.{u} (Fin M ⊕ Fin n)) :=
  w634969 k (w776099 k (ULift.{u} (Fin M)))
    (w643991 k (ULift.{u} (Fin M))) M (𝟙 _) (w865023 k M n) n (w473469 k M n)

private def w080826 (k : Type u) [Field k] (M n : ℕ) :
    w776099 k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (w437722 k M n) :=
  (w776099 k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (w185053 k M n))

private theorem w174162 (k : Type u) [Field k] (M n : ℕ) :
    w430725 k M n ≫ w643991 k (ULift.{u} (Fin M ⊕ Fin n)) =
      w657146 (w776099 k (ULift.{u} (Fin M))) (w865023 k M n) ≫
        w643991 k (ULift.{u} (Fin M)) :=
  w693274 k (w776099 k (ULift.{u} (Fin M)))
    (w643991 k (ULift.{u} (Fin M))) M (𝟙 _) (w865023 k M n) n (w473469 k M n)

private theorem w668702 (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (w430725 k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (w437722 k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := w632371 k (w776099 k (ULift.{u} (Fin M)))
    (w643991 k (ULift.{u} (Fin M))) M (𝟙 _) (w865023 k M n) n (w473469 k M n) a
  rw [Category.comp_id, w153529] at h
  exact h

private theorem w935551 (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (w430725 k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (w437722 k M n)).inv (MvPolynomial.X j) :=
  w162016 k (w776099 k (ULift.{u} (Fin M)))
    (w643991 k (ULift.{u} (Fin M))) M (𝟙 _) (w865023 k M n) n (w473469 k M n) j

private theorem w774678 (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤)) :
    (w080826 k M n).appTop ((Scheme.ΓSpecIso (w437722 k M n)).inv r) =
      w185053 k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (w185053 k M n))).appTop
        ((Scheme.ΓSpecIso (w437722 k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(w776099 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (w185053 k M n r) :=
    w679819 (CommRingCat.ofHom (w185053 k M n)) r
  have h2 : (w080826 k M n).appTop ((Scheme.ΓSpecIso (w437722 k M n)).inv r) =
      ((w776099 k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (w185053 k M n))).appTop
          ((Scheme.ΓSpecIso (w437722 k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem w807246 (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(w185053 k M n) := by
  have hcomp : w080826 k M n ≫ w430725 k M n =
      𝟙 (w776099 k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply w608731
      intro t
      rw [Category.assoc, Category.id_comp, w174162, w164807,
        w164807, w153529, w803065, w774678,
        w797958, ← w164807, w999847]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [w164807, w668702, w774678, w797958,
          w559452, w345223]
      · rw [w164807, w935551, w774678, w761857,
          w345223]
  intro x
  refine ⟨(Scheme.ΓSpecIso (w437722 k M n)).hom ((w430725 k M n).appTop x), ?_⟩
  have hx : (w080826 k M n).appTop ((w430725 k M n).appTop x) = x := by
    rw [← w164807, hcomp, w345223]
  rw [← w774678 k M n
    ((Scheme.ΓSpecIso (w437722 k M n)).hom ((w430725 k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem w983841 (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ w776099 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (w158145 e) (rel j)
  exact ⟨P, hP⟩

theorem w055893 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (w191004 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ w776099 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ w643991 k (ULift.{u} (Fin M)) = w191004)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((w634969 k A w191004 M e σ n b).appTop).hom =
      Ideal.map ((w211490 k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => w185053 k M n (lift j)) := by
  have w070994 : Function.Surjective ⇑((e.appTop).hom) :=
    w158145 e
  have w428092 : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ w070994
  have w728672 : Function.Surjective ⇑(w185053 k M n) := w807246 k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤),
      ((w634969 k A w191004 M e σ n b).appTop).hom (w185053 k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => w163713 k A w191004 M e σ n b he p
  have w586911 : RingHom.ker (((w634969 k A w191004 M e σ n b).appTop).hom.comp
        (w185053 k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have w651658 : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ w428092 _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have w969179 : Ideal.comap (w185053 k M n)
        (RingHom.ker ((w634969 k A w191004 M e σ n b).appTop).hom) =
      RingHom.ker (((w634969 k A w191004 M e σ n b).appTop).hom.comp (w185053 k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (w185053 k M n).comp
      (MvPolynomial.C :
        Γ(w776099 k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(w776099 k (ULift.{u} (Fin M)), ⊤))
      = ((w211490 k M n).appTop).hom := by
    ext t
    exact w797958 k M n t
  have main := Ideal.map_comap_of_surjective (w185053 k M n) w728672
    (RingHom.ker ((w634969 k A w191004 M e σ n b).appTop).hom)
  rw [w969179, w586911, w651658, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(w185053 k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => w185053 k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem w294440 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (w191004 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ w776099 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(w776099 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((w634969 k A w191004 M e σ n b).appTop f)) :
    (Opens.map (w634969 k A w191004 M e σ n b).base).obj
        ((w776099 k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (w634969 k A w191004 M e σ n b).base).obj
        ((w776099 k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((w634969 k A w191004 M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((w634969 k A w191004 M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end w947660

end
