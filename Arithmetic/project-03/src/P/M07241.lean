import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w852927

variable {k : Type} [Field k]

lemma v075329 {G₀ G : w873680 k} (j : G₀ ⟶ G) [IsOpenImmersion j.hom.hom.left]
    {Z : Over (Spec (.of k))} (g : Z ⟶ G.X)
    (hg : Set.range g.left.base ⊆ Set.range j.hom.hom.left.base) :
    ∃ h : Z ⟶ G₀.X, h ≫ j.hom.hom = g := by
  refine ⟨Over.homMk (IsOpenImmersion.lift j.hom.hom.left g.left hg) ?_, ?_⟩
  · rw [← Over.w j.hom.hom, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w g]
  · ext1
    simp [IsOpenImmersion.lift_fac]

lemma v688444 {G₀ G : w873680 k} (j : G₀ ⟶ G) {Z : Over (Spec (.of k))}
    (h : Z ⟶ G₀.X) (z : Z.left) : (h ≫ j.hom.hom).left.base z ∈ Set.range j.hom.hom.left.base :=
  ⟨h.left.base z, rfl⟩

end w852927

theorem w915685 : w824313 := by
  intro k _ G₀ G _ j n hft hj w796801 Ω _ _
  have : LocallyOfFiniteType G.X.hom := hft.1
  have : QuasiCompact G.X.hom := hft.2
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let Y : Over (Spec (.of k)) :=
    Over.mk (pullback.snd G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  let w387513 : Y ⟶ G.X :=
    Over.homMk (pullback.fst G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
      pullback.condition
  let sY : Y ⟶ spec k Ω :=
    Over.homMk (pullback.snd G.X.hom (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) rfl
  let U := Set.range j.hom.hom.left.base
  have hU : IsOpen U := j.hom.hom.left.isOpenEmbedding.isOpen_range
  let W : (spec k Ω ⟶ G.X) → Set Y.left := fun P => (w387513 * (sY ≫ P)⁻¹).left.base ⁻¹' U
  have hW : ∀ P, IsOpen (W P) := fun P => hU.preimage (w387513 * (sY ≫ P)⁻¹).left.base.hom.continuous
  have w547274 : ∀ P : spec k Ω ⟶ G.X, ∃ y, y ∈ W P := by
    intro P
    let w785456 : spec k Ω ⟶ Y := Over.homMk (pullback.lift P.left (𝟙 _) (by simp))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
        rw [pullback.lift_snd_assoc, Category.id_comp]
        rfl)
    have h1 : w785456 ≫ w387513 = P := by
      ext1
      exact pullback.lift_fst _ _ _
    have h2 : w785456 ≫ sY = 𝟙 _ := by
      ext1
      exact pullback.lift_snd _ _ _
    have h3 : w785456 ≫ (w387513 * (sY ≫ P)⁻¹) = (1 : _ ⟶ G₀.X) ≫ j.hom.hom := by
      rw [MonObj.one_comp, comp_mul, GrpObj.comp_inv, h1, ← Category.assoc, h2, Category.id_comp,
        mul_inv_cancel]
    obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    refine ⟨w785456.left.base x, ?_⟩
    show (w785456 ≫ (w387513 * (sY ≫ P)⁻¹)).left.base x ∈ U
    rw [h3]
    exact w852927.v688444 j _ _
  have w562577 : ∀ (P Q : spec k Ω ⟶ G.X) y, y ∈ W P → y ∈ W Q →
      ∃ h : spec k Ω ⟶ G₀.X, h ≫ j.hom.hom = P * Q⁻¹ := by
    intro P Q y hP hQ
    let Z : Over (Spec (.of k)) := Over.mk (Y.left.fromSpecResidueField y ≫ Y.hom)
    let t : Z ⟶ Y := Over.homMk (Y.left.fromSpecResidueField y) rfl
    have key : ∀ R : spec k Ω ⟶ G.X, y ∈ W R → ∃ a : Z ⟶ G₀.X,
        a ≫ j.hom.hom = t ≫ (w387513 * (sY ≫ R)⁻¹) := by
      intro R hR
      apply w852927.v075329
      rintro _ ⟨z, rfl⟩
      have hz : (t.left.base z) = y := by
        rw [← Set.mem_singleton_iff, ← Scheme.range_fromSpecResidueField]
        exact ⟨z, rfl⟩
      show (w387513 * (sY ≫ R)⁻¹).left.base (t.left.base z) ∈ U
      rw [hz]
      exact hR
    obtain ⟨a, ha⟩ := key P hP
    obtain ⟨b, hb⟩ := key Q hQ
    have hab : (a⁻¹ * b) ≫ j.hom.hom = (t ≫ sY) ≫ (P * Q⁻¹) := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, ha, hb]
      simp only [comp_mul, GrpObj.comp_inv, Category.assoc]
      group
    apply w852927.v075329
    rintro _ ⟨x, rfl⟩
    obtain ⟨z⟩ : Nonempty (Spec (Y.left.residueField y)) := inferInstance
    have hx : (t ≫ sY).left.base z = x := Subsingleton.elim (α := Spec (.of Ω)) _ _
    rw [← hx]
    show ((t ≫ sY) ≫ (P * Q⁻¹)).left.base z ∈ _
    rw [← hab]
    exact w852927.v688444 j _ _
  have h1 : IsLocallyNoetherian Y.left := by dsimp [Y]; infer_instance
  have h2 : CompactSpace Y.left := by dsimp [Y]; infer_instance
  have : IsNoetherian Y.left := { toIsLocallyNoetherian := h1, toCompactSpace := h2 }
  have hgen : ∀ C ∈ irreducibleComponents Y.left, ∃ e, IsGenericPoint e C := fun C hC =>
    QuasiSober.sober hC.1
      (isClosed_of_mem_irreducibleComponents C hC)
  choose gp hgp using hgen
  have hcomp : (irreducibleComponents Y.left).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcover : {P : spec k Ω ⟶ G.X | P ^ n = 1} ⊆
      ⋃ (C) (hC : C ∈ irreducibleComponents Y.left), {P | P ^ n = 1 ∧ gp C hC ∈ W P} := by
    intro P hP
    obtain ⟨y, hy⟩ := w547274 P
    obtain ⟨C, hC, w567796⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y}
      isIrreducible_singleton
    exact Set.mem_iUnion₂.2 ⟨C, hC, hP, ((hgp C hC).specializes (w567796 rfl)).mem_open (hW P) hy⟩
  refine (hcomp.biUnion' fun C hC => ?_).subset hcover
  rcases Set.eq_empty_or_nonempty {P : spec k Ω ⟶ G.X | P ^ n = 1 ∧ gp C hC ∈ W P} with
    hE | ⟨Q, w398051, hQ⟩
  · rw [hE]
    exact Set.finite_empty
  refine ((w796801 Ω).image fun R => R ≫ j.hom.hom * Q).subset ?_
  rintro P ⟨w773064, hP⟩
  obtain ⟨h, hh⟩ := w562577 P Q _ hP hQ
  refine ⟨h, ?_, by simp only [hh, inv_mul_cancel_right]⟩
  show h ^ n = 1
  apply (cancel_mono j.hom.hom).1
  rw [MonObj.pow_comp, hh, MonObj.one_comp, mul_pow, inv_pow, w773064, w398051, inv_one, _root_.mul_one]

end w439130.w611278.w732448
