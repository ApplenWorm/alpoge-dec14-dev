import Mathlib
import R.M92452
import R.M94334
import R.M25534
import R.M08729
import R.M59985
import R.M20984
import R.M97060
import R.M88821
import R.M08767
import R.M25199
import R.M24582
import R.M43004
import R.M30912
import R.M17658
import R.M91027
import R.M20838
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

abbrev w881759 (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  w776099 k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def w813101 (k : Type u) [Field k] (M : ℕ) :
    ↑((w881759 k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem w960543 (k : Type u) [Field k] (M : ℕ) :
    w813101 k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem w096545 (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    w813101 k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem w580865 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ w918657 k M 1))) (w813101 k M) = 0 := by
  have h1 := w930754 k M 1 (0 : Fin 1)
  rw [w817222] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w960543, h1, map_zero]

def w411750 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((w881759 k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (w211490 k M 1))) G

def w351537 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (w881759 k M).Opens :=
  (w881759 k M).basicOpen (w411750 k M G)

private theorem w152061 {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _

theorem w103166 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w411750 k M G)) :=
  w152061 (w411750 k M G)

def w402284 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (w103166 k M G).unit

@[simp]
theorem w149874 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (w402284 k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w411750 k M G) :=
  IsUnit.unit_spec _

private theorem w237645 (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ w776099 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ w211490 k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w559452]

private theorem w399782 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(w351537 k M G) : Scheme.{u}) ⟶ w881759 k M,
      f ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          w317148 f ⟨Sum.inl a⟩ = w317148 (w351537 k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (w813101 k M) = s ∧
      f ≫ w211490 k M 1 = (w351537 k M G).ι ≫ w211490 k M 1 := by
  obtain ⟨f, w257393, w721131⟩ :
      ∃ f : (↑(w351537 k M G) : Scheme.{u}) ⟶ w881759 k M,
        f ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  w317148 (w351537 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              w317148 (w351537 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, w257393, ?_, ?_, ?_⟩
  · intro a
    exact (w817222 f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (w721131 (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact w721131 (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ w211490 k M 1) ≫ w643991 k (ULift.{u, 0} (Fin M)) =
          ((w351537 k M G).ι ≫ w211490 k M 1) ≫
            w643991 k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, w999847, w257393]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (w237645 k M f j).trans
        ((w721131 (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((w817222 (w351537 k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (w237645 k M (w351537 k M G).ι j).symm))

def w889074 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(w351537 k M G) : Scheme.{u}) ⟶ w881759 k M :=
  (w399782 k M G s).choose

theorem w269550 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    w889074 k M G s ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (w399782 k M G s).choose_spec.1

theorem w465835 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    w317148 (w889074 k M G s) ⟨Sum.inl a⟩ =
      w317148 (w351537 k M G).ι ⟨Sum.inl a⟩ :=
  (w399782 k M G s).choose_spec.2.1 a

theorem w696244 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w889074 k M G s))) (w813101 k M) = s :=
  (w399782 k M G s).choose_spec.2.2.1

@[simp]
theorem w649810 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    w889074 k M G s ≫ w211490 k M 1 = (w351537 k M G).ι ≫ w211490 k M 1 :=
  (w399782 k M G s).choose_spec.2.2.2

@[simp]
theorem w576729 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : w776099 k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    w889074 k M G s ≫ w211490 k M 1 ≫ g = (w351537 k M G).ι ≫ w211490 k M 1 ≫ g := by
  rw [← Category.assoc, w649810, Category.assoc]

private theorem w303387 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(w881759 k M)) :
    y ∈ w351537 k M G ↔
      (w211490 k M 1).base y ∈ (w776099 k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (w881759 k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (w211490 k M 1) G)))

private theorem w878097 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(w351537 k M G) : Scheme.{u}) ⟶ (↑(w351537 k M G) : Scheme.{u}),
      g ≫ (w351537 k M G).ι = w889074 k M G s := by
  have hrange : Set.range (w889074 k M G s).base ⊆
      Set.range (w351537 k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (w211490 k M 1).base ((w889074 k M G s).base x) =
        (w211490 k M 1).base ((w351537 k M G).ι.base x) :=
      congrArg (fun f : (↑(w351537 k M G) : Scheme.{u}) ⟶
          w776099 k (ULift.{u, 0} (Fin M)) => f.base x)
        (w649810 k M G s)
    have hx : (w351537 k M G).ι.base x ∈ w351537 k M G := by
      have h0 : (w351537 k M G).ι.base x ∈ Set.range (w351537 k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (w303387 k M G ((w351537 k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (w303387 k M G ((w889074 k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (w351537 k M G).ι (w889074 k M G s) hrange,
    IsOpenImmersion.lift_fac (w351537 k M G).ι (w889074 k M G s) hrange⟩

def w388437 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(w351537 k M G) : Scheme.{u}) ⟶ (↑(w351537 k M G) : Scheme.{u}) :=
  (w878097 k M G s).choose

@[simp]
theorem w680520 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    w388437 k M G s ≫ (w351537 k M G).ι = w889074 k M G s :=
  (w878097 k M G s).choose_spec

@[simp]
theorem w827474 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : w881759 k M ⟶ Z) :
    w388437 k M G s ≫ (w351537 k M G).ι ≫ g = w889074 k M G s ≫ g := by
  rw [← Category.assoc, w680520]

private theorem w611238 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem w604604 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  w611238 ρ F

def w827794 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (w604604 k M ρ F).choose

@[simp]
theorem w473714 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (w827794 k M ρ F) = F :=
  (w604604 k M ρ F).choose_spec

abbrev w066170 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ w881759 k M :=
  ρ ≫ w918657 k M 1

private theorem w623359 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    w411750 k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (w211490 k M 1))) G :=
  rfl

private theorem w817201 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w889074 k M G s))) (w411750 k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w411750 k M G) := by
  rw [w623359, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, w649810]

private theorem w653759 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w388437 k M G s))) ((w402284 k M G).val) =
      (w402284 k M G).val := by
  rw [w149874, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, w680520,
    w817201]

private theorem w131882 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w388437 k M G s))) (((w402284 k M G)⁻¹).val) =
      ((w402284 k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (w388437 k M G s)))
      (((w402284 k M G)⁻¹).val) * (w402284 k M G).val = 1 := by
    rw [← w653759 k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem w507595 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (w388437 k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w813101 k M)) :
    w388437 k M G s ≫ w388437 k M G t = 𝟙 _ := by
  rw [← cancel_mono (w351537 k M G).ι, Category.assoc, w680520, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (w388437 k M G s ≫ w889074 k M G t) ≫
        w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, w269550, ← Category.assoc, w680520,
        w269550]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← w817222 (w889074 k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        w465835,
        w817222 (w351537 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, w680520,
        ← w817222 (w889074 k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        w465835,
        w817222 (w351537 k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← w096545 k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        w696244, ht]

private theorem w351908 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (w388437 k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w813101 k M) +
        ((w402284 k M G)⁻¹).val)) := by
  refine ⟨⟨w388437 k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w813101 k M) -
        ((w402284 k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply w507595
    rw [map_sub, w131882, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, w680520, w696244]
    ring
  · apply w507595
    rw [map_add, w131882, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, w680520, w696244]
    ring

private theorem w480512 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ w918657 k M 1).base).obj (w351537 k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(w351537 k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (w351537 k M G).ι ≫ w211490 k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (w351537 k M G).ι)))
          (w813101 k M * w411750 k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) := by
    have w734129 : IsClosedImmersion (ρ ≫ w918657 k M 1) := inferInstance
    infer_instance
  have hiso := w351908 k M G
  refine ⟨((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) ≫
      w388437 k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι))
        (w813101 k M) + ((w402284 k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, w827474, w649810, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, w636731,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w813101 k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact w580865 k M _
    rw [Category.assoc, w680520, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      w696244, w817201, ← w149874, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem w254672 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(w351537 k M (w827794 k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (w351537 k M (w827794 k M ρ F)).ι ≫ w211490 k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (w351537 k M (w827794 k M ρ F)).ι)))
          (w813101 k M * w411750 k M (w827794 k M ρ F)) = 1 := by
  refine w480512 k M ρ (w827794 k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ w918657 k M 1)))
      (w411750 k M (w827794 k M ρ F)) = F := by
    rw [w623359, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      w636731, Category.comp_id, w473714]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ w918657 k M 1)
      (w411750 k M (w827794 k M ρ F))).symm

def w687877 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(w351537 k M (w827794 k M ρ F)) : Scheme.{u}) :=
  (w254672 k M ρ F).choose

theorem w368525 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (w687877 k M ρ F) :=
  (w254672 k M ρ F).choose_spec.1

instance w129073 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (w687877 k M ρ F) :=
  w368525 k M ρ F

theorem w199723 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    w687877 k M ρ F ≫ (w351537 k M (w827794 k M ρ F)).ι ≫ w211490 k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (w254672 k M ρ F).choose_spec.2.1

def w833334 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ w881759 k M :=
  w687877 k M ρ F ≫ (w351537 k M (w827794 k M ρ F)).ι

theorem w535532 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w833334 k M ρ F)))
        (w813101 k M * w411750 k M (w827794 k M ρ F)) = 1 :=
  (w254672 k M ρ F).choose_spec.2.2

private theorem w261942 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem w224053 {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem w486963 {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, w134881⟩ := hg.isClosed_iff.1 hC
  have w102701 : g '' C = D ∩ Set.range g := by
    rw [← w134881, Set.image_preimage_eq_inter_range]
  have w214820 : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, w102701]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, w102701]
      exact ⟨hx.1, h2 hx.2⟩
  rw [w214820]
  exact hD.inter hW

theorem w102244 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (w833334 k M ρ F) := by
  have hpre : IsPreimmersion (w833334 k M ρ F) := by
    show IsPreimmersion (w687877 k M ρ F ≫ (w351537 k M (w827794 k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (w833334 k M ρ F)))
      (w813101 k M * w411750 k M (w827794 k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, w535532, sub_self]
  have hind : Topology.IsInducing (w351537 k M (w827794 k M ρ F)).ι.base :=
    (w351537 k M (w827794 k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (w687877 k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (w687877 k M ρ F)).isClosed_range
  have heq : Set.range (w833334 k M ρ F).base =
      (w351537 k M (w827794 k M ρ F)).ι.base '' Set.range (w687877 k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(w687877 k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((w881759 k M).basicOpen
      (w813101 k M * w411750 k M (w827794 k M ρ F) - 1) : (w881759 k M).Opens) :
        Set ↥(w881759 k M))ᶜ) :=
    ((w881759 k M).basicOpen
      (w813101 k M * w411750 k M (w827794 k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (w833334 k M ρ F).base ⊆
      ((((w881759 k M).basicOpen
        (w813101 k M * w411750 k M (w827794 k M ρ F) - 1) : (w881759 k M).Opens) :
          Set ↥(w881759 k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (w833334 k M ρ F) ⁻¹ᵁ ((w881759 k M).basicOpen
        (w813101 k M * w411750 k M (w827794 k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (w833334 k M ρ F)))
          (w813101 k M * w411750 k M (w827794 k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact w224053 _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((w881759 k M).basicOpen
      (w813101 k M * w411750 k M (w827794 k M ρ F) - 1) : (w881759 k M).Opens) :
        Set ↥(w881759 k M))ᶜ) ⊆ Set.range (w351537 k M (w827794 k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (w881759 k M).basicOpen
        (w813101 k M * w411750 k M (w827794 k M ρ F) - 1) := hx
    rw [(w881759 k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (w881759 k M).basicOpen (w411750 k M (w827794 k M ρ F)) := by
      rw [(w881759 k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact w261942 _ (w813101 k M)
        (w411750 k M (w827794 k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact w486963 _ hind _ _ heq hC _ hW h1 h2

instance w830102 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (w833334 k M ρ F) :=
  w102244 k M ρ F

theorem w376639 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ w643991 k (ULift.{u, 0} (Fin M)) = p) :
    w833334 k M ρ F ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := w199723 k M ρ F
  have h2 : w687877 k M ρ F ≫ (w351537 k M (w827794 k M ρ F)).ι ≫ w211490 k M 1 ≫
        w643991 k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ w643991 k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((w351537 k M (w827794 k M ρ F)).ι) (w211490 k M 1),
      ← Category.assoc (w687877 k M ρ F), h1, Category.assoc]
  show (w687877 k M ρ F ≫ (w351537 k M (w827794 k M ρ F)).ι) ≫
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← w999847 k M 1, h2, hp]

private theorem w180731 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (w306482 : IsClosedImmersion (g ≫ O.ι))
    (h : w368123 (O.ι ≫ s) g c) :
    w368123 s (g ≫ O.ι) c := by
  have := hcg
  have := w306482
  rw [w597691]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, w547959⟩ := (w597691 (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, w992829, hψ, hmem⟩ :
      ∃ (W : Y.Opens) (ψ : (↑W : Scheme.{u}) ⟶ (↑U : Scheme.{u})),
        IsIso ψ ∧ ψ ≫ (U.ι ≫ O.ι) = W.ι ∧ (g ≫ O.ι).base x ∈ W := by
    have hrange : Set.range (U.ι ≫ O.ι).base =
        Set.range (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rfl
    refine ⟨Scheme.Hom.opensRange (U.ι ≫ O.ι),
      (IsOpenImmersion.isoOfRangeEq (U.ι ≫ O.ι)
        (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι hrange).inv, inferInstance,
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange, ?_⟩
    have hxr : g.base x ∈ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨y, hy⟩ := hxr
    exact ⟨y, congrArg (⇑O.ι) hy⟩
  have := w992829
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [w830706] at w547959
    rw [w830706, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, w375493 g O.ι, w547959,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def w812719 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(w351537 k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w813101 k M) +
    ((w402284 k M G)⁻¹).val

private theorem w102339 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    w812719 k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (w351537 k M G).ι)) (w813101 k M) +
        ((w402284 k M G)⁻¹).val :=
  rfl

private theorem w841290 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (w388437 k M G (w812719 k M G)) :=
  w351908 k M G

private theorem w196248 (w387345 : w650846.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((w776099 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ w918657 k M 1).base).obj (w351537 k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(w351537 k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (w287884 : IsClosedImmersion (e ≫ (w351537 k M G).ι))
    (w424751 : e ≫ (w351537 k M G).ι ≫ w211490 k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (w351537 k M G).ι)))
      (w813101 k M * w411750 k M G) = 1)
    (h : w368123 (w643991 k (ULift.{u, 0} (Fin M))) ρ c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (w351537 k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (w388437 k M G (w812719 k M G)) := w841290 k M G
  have hE : ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) ≫
      (asIso (w388437 k M G (w812719 k M G))).hom = e := by
    show ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) ≫ w388437 k M G (w812719 k M G) = e
    rw [← cancel_mono (w351537 k M G).ι, Category.assoc, w680520]
    have w598901 : (e ≫ (w351537 k M G).ι) ≫
          w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) ≫
            w889074 k M G (w812719 k M G)) ≫
          w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, w269550,
        ← Category.assoc ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G), morphismRestrict_ι,
        ← w999847 k M 1, ← Category.assoc (w351537 k M G).ι, ← Category.assoc e, w424751]
      simp only [Category.assoc]
      rw [w651916]
    refine AffineSpace.hom_ext ?_ ?_
    · exact w598901.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (w351537 k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (w351537 k M G).ι ≫ w211490 k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← w559452 k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) ≫
                w889074 k M G (w812719 k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (w351537 k M G).ι ≫ w211490 k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [w424751, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← w817222 (w889074 k M G (w812719 k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            w465835, w817222, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← w817222 (w918657 k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            w819400]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (w351537 k M G).ι)))
              (w813101 k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (w351537 k M G).ι)))
              (w411750 k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (w351537 k M G).ι)))
              (w411750 k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G))) ((w402284 k M G).val) := by
          rw [w149874, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, w623359, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, w636731,
            Category.comp_id, w424751]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G))) (((w402284 k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G))) ((w402284 k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have w586463 : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) ≫
                w889074 k M G (w812719 k M G)))) (w813101 k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G))) (((w402284 k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w696244,
            w102339, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, w580865, zero_add]
        rw [hX] at hu
        rw [← w096545 k M b, w586463]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ w918657 k M 1) (c + 1) := w368123.w048473 w387345 k ρ 1 h
  have H2 := H1.w479251 (w351537 k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ w918657 k M 1) (w351537 k M G)
      ((Opens.map (ρ ≫ w918657 k M 1).base).obj (w351537 k M G)) le_rfl =
      ((ρ ≫ w918657 k M 1) ∣_ w351537 k M G) := by
    rw [← cancel_mono (w351537 k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (w388437 k M G (w812719 k M G))).hom ≫
        ((w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show w388437 k M G (w812719 k M G) ≫
        ((w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [w827474, w269550]
  have w478572 := H2.w676922 (asIso (w388437 k M G (w812719 k M G)))
    ((w351537 k M G).ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at w478572
  exact w180731 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (w351537 k M G) e hce w287884 w478572

theorem w448896 (w387345 : w650846.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : w368123 (w643991 k (ULift.{u, 0} (Fin M))) ρ c) :
    w368123 (w643991 k (ULift.{u, 0} (Fin (M + 1))))
      (w833334 k M ρ F ≫
        (w128138 (w374198.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ w918657 k M 1)))
      (w411750 k M (w827794 k M ρ F)) = F := by
    rw [w623359, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      w636731, Category.comp_id, w473714]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ w918657 k M 1).base).obj (w351537 k M (w827794 k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ w918657 k M 1)
        (w411750 k M (w827794 k M ρ F))).symm
  have key : w368123 (w643991 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (w833334 k M ρ F) (c + 1) :=
    w196248 w387345 k M c ρ (w827794 k M ρ F) (A.basicOpen F) hV
      (w687877 k M ρ F)
      (w368525 k M ρ F) (w102244 k M ρ F)
      (w199723 k M ρ F) (w535532 k M ρ F) h
  exact key.w676922 (w128138 (w374198.{u} M 1) (Spec (CommRingCat.of k)))
    (w643991 k (ULift.{u, 0} (Fin (M + 1))))
    (w813007 k (w374198.{u} M 1))

end w947660

end
