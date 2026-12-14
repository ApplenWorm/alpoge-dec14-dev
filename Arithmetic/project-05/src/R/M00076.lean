import Mathlib
import R.M97060
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace w947660

theorem w864848 (k : Type u) [Field k] (m : ℕ) :
    w774289 k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [w583822]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem w805407 (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    w774289 k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [w583822, h]

def w679471 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    w517865 k m ⟶ w517865 k m :=
  AffineSpace.homOfVector (w382548 k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem w679703 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    w679471 k m S s ≫ w382548 k m = w382548 k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem w228499 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (w679471 k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem w990975 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (w679471 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [w228499 k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem w488047 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (w679471 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [w228499 k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem w503763 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (w679471 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [w228499 k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem w918110 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (w774289 k m {j}).comap (w679471 k m S s) =
      w774289 k m {j} * w774289 k m {s} := by
  rw [w805407, w805407,
    Scheme.IdealSheafData.w062150,
    ← Scheme.IdealSheafData.w424270, Ideal.map_span, Set.image_singleton,
    w990975 k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem w774592 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (w774289 k m {s}).comap (w679471 k m S s) = w774289 k m {s} := by
  rw [w805407, Scheme.IdealSheafData.w062150,
    Ideal.map_span, Set.image_singleton, w488047 k m S s]

theorem w797169 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (w774289 k m {j}).comap (w679471 k m S s) = w774289 k m {j} := by
  rw [w805407, Scheme.IdealSheafData.w062150,
    Ideal.map_span, Set.image_singleton, w503763 k m S s j hj]

theorem w408360 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (w774289 k m S).comap (w679471 k m S s) = w774289 k m {s} := by
  have key : Ideal.map ((w679471 k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (w679471 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (w679471 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact w488047 k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [w990975 k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (w679471 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((w679471 k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [w488047 k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [w583822, Scheme.IdealSheafData.w062150, key,
    w805407]

theorem w287915 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : w624375 p U m) (c₁ : w624375 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ w679471 k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.w230504 T).comap g =
      ((w774289 k m T).comap (w679471 k m S s)).comap c₁.map := by
  rw [w624375.w165618, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem w503286 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : w624375 p U m) (c₁ : w624375 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ w679471 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.w230504 {j}).comap g = c₁.w230504 {j} * c₁.w230504 {s} := by
  rw [w287915 c c₁ g hg {j},
    w918110 k m S s j hj hjs,
    Scheme.IdealSheafData.w918994]
  rfl

theorem w677896 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : w624375 p U m) (c₁ : w624375 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ w679471 k m S s = g ≫ c.map) :
    (c.w230504 {s}).comap g = c₁.w230504 {s} := by
  rw [w287915 c c₁ g hg {s},
    w774592 k m S s]
  rfl

theorem w388722 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : w624375 p U m) (c₁ : w624375 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ w679471 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.w230504 {j}).comap g = c₁.w230504 {j} := by
  rw [w287915 c c₁ g hg {j},
    w797169 k m S s j hj]
  rfl

theorem w044804 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : w624375 p U m) (c₁ : w624375 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ w679471 k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.w230504 S).comap g = c₁.w230504 {s} := by
  rw [w287915 c c₁ g hg S,
    w408360 k m S s hs]
  rfl

end w947660

end
