import P.M45419

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194

namespace w261947

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w616224 {Y : v827334 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : w200862 Y f) :
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsReduced X ∧ Nonempty X := by
  obtain ⟨ι, η, hι, hcov, -⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (Fin (Y.M + 1))
    (fun b => Spec (CommRingCat.of (Y.w667821 b))) ι hcov
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin (Y.M + 1)))
  have : ∀ b, IsReduced (𝒰.X b) := fun b =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (Y.w667821 b))))
  have : ∀ b, CompactSpace (𝒰.X b) := fun b =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Y.w667821 b))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b => ?_
    change LocallyOfFiniteType (ι b ≫ f)
    rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  · have := 𝒰.compactSpace
    infer_instance
  · exact IsReduced.of_openCover _ 𝒰
  · exact ⟨(ι 0).base (Classical.arbitrary _)⟩

theorem w963483 {Y : v827334 k K} {X X' : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (g : X' ⟶ X) [IsIso g] (h : w200862 Y f) : w200862 Y (g ≫ f) := by
  obtain ⟨ι, η, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, η ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

end w261947

theorem w110373
    (resolution : ∃ R : w947660.w748736.{0}, w947660.w530566 R) :
    w731823 := by
  intro hS hB k K _ _ _ _ ⟨Y₀⟩
  obtain ⟨R, hR⟩ := resolution
  obtain ⟨X, f, w896554⟩ := hS k K Y₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := w261947.w616224 w896554
  obtain ⟨w387345, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  have htop : Nonempty (R k X f).top :=
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).v387898 ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩
  have key : ∀ i, i ≤ (R k X f).length →
      ∃ Y : v827334 k K, w200862 Y ((R k X f).w011900 i ≫ f) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd : (R k X f).v105279 (Nat.zero_le 0) = 𝟙 _ := by
        rw [w947660.w129261.v105279, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      have : IsIso ((R k X f).w011900 0) := by
        rw [w947660.w129261.w011900, hd]
        infer_instance
      exact ⟨Y₀, w261947.w963483 _ w896554⟩
    | succ i ih =>
      intro hi
      obtain ⟨w428320, w413901⟩ := ih (Nat.le_of_succ_le hi)
      have w713276 : Nonempty ((R k X f).v482225 (i + 1)) := ⟨((R k X f).v105279 hi).base htop.some⟩
      obtain ⟨Y', hY'⟩ := hB k K w428320 _ _ _ ((R k X f).w058096 i) ((R k X f).center i) w413901
        ((R k X f).w422292 i hi) w713276
      refine ⟨Y', ?_⟩
      rw [← (R k X f).w258410 (Nat.le_succ i), Category.assoc]
      exact hY'
  obtain ⟨Y, hY⟩ := key _ le_rfl
  refine ⟨Y, fun b => ?_⟩
  obtain ⟨ι, _, hι, _, _⟩ := hY
  have := (hι b).1
  have : Smooth ((R k X f).w011900 (R k X f).length ≫ f) := w387345
  have hs : Smooth (ι b ≫ (R k X f).w011900 (R k X f).length ≫ f) := inferInstance
  rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

end w439130.w772194
