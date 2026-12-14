import P.M42263

noncomputable section

namespace w439130.w285463



namespace w036697
open CategoryTheory AlgebraicGeometry

variable {F : Type} [Field F] (C : w285463 F)

lemma w846797 (z : Spec (CommRingCat.of F)) : z.asIdeal.IsPrime := PrimeSpectrum.isPrime z

attribute [local instance] w846797

def φ (y : C.X) : CommRingCat.of F ⟶ C.X.residueField y :=
  Spec.preimage (C.X.fromSpecResidueField y ≫ C.hom)

lemma w488375 (y : C.X) : Spec.map (φ C y) = C.X.fromSpecResidueField y ≫ C.hom :=
  Spec.map_preimage _

lemma w514851 (y : C.X) : φ C y = CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
    (Scheme.Spec.residueFieldIso _ (C.hom y)).inv ≫ C.hom.residueFieldMap y := by
  apply Spec.map_injective
  rw [w488375, Spec.map_comp, Spec.map_comp, Category.assoc,
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

lemma w110424 (y : C.X) : Function.Surjective
    (CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) := by
  have : (C.hom y).asIdeal.IsMaximal := by
    simpa [(C.hom y).asIdeal.eq_bot_of_prime] using Ideal.bot_isMaximal
  have h1 := (C.hom y).asIdeal.algebraMap_residueField_surjective
  have h2 : Function.Surjective (Scheme.Spec.residueFieldIso _ (C.hom y)).inv :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact h2.comp h1

lemma w184846 (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (C.hom.residueFieldMap y) := by
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  unfold Scheme.Hom.residueDegree
  rw [← Subalgebra.bot_eq_top_iff_finrank_eq_one, Algebra.eq_top_iff]
  simp only [Algebra.mem_bot, Set.mem_range]
  exact Iff.rfl

lemma w921859 (y : C.X) :
    C.hom.residueDegree y = 1 ↔ Function.Surjective (φ C y) := by
  rw [w184846, w514851]
  constructor
  · intro h
    exact h.comp (w110424 C y)
  · intro h b
    obtain ⟨a, ha⟩ := h b
    exact ⟨(CommRingCat.ofHom (algebraMap F (C.hom y).asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv) a, by rw [← ha]; rfl⟩

lemma w296116 (y : C.X) (hy : IsClosed {y}) : 0 < C.hom.residueDegree y := by
  have : IsFinite (C.X.fromSpecResidueField y ≫ C.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.mp hy
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  rw [← w488375, IsFinite.SpecMap_iff, w514851] at this
  have hψ : (C.hom.residueFieldMap y).hom.Finite :=
    RingHom.Finite.of_comp_finite (f := (CommRingCat.Hom.hom
      (Scheme.Spec.residueFieldIso _ (C.hom y)).inv).comp (algebraMap F _)) this
  let := (C.hom.residueFieldMap y).hom.toAlgebra
  have : Module.Finite _ _ := hψ
  exact Module.finrank_pos

lemma w505069 (p : C.v294081) : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))) ∧
    ∀ _ : IsIso (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F)))),
      p.1 = Spec.map (inv (φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))))) ≫
        C.X.fromSpecResidueField (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) := by
  have hp := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F C.X p.1
  set τ := C.X.descResidueField (Scheme.stalkClosedPointTo p.1)
  have h1 : φ C (p.1 (IsLocalRing.closedPoint ↑(CommRingCat.of F))) ≫ τ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, w488375, Spec.map_id, ← Category.assoc, hp, p.2]
  have hτ : IsIso τ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨RingHom.injective τ.hom, fun a => ⟨φ C _ a, ?_⟩⟩
    change (φ C _ ≫ τ) a = a
    rw [h1]; rfl
  have h2 : φ C _ = inv τ := IsIso.eq_inv_of_inv_hom_id h1
  refine ⟨by rw [h2]; infer_instance, fun _ => ?_⟩
  have h3 : inv (φ C _) = τ := by simp [h2]
  rw [h3]
  exact hp.symm

lemma w717151 (p : C.v294081) : IsIso (φ C p.v903378) ∧
    ∀ _ : IsIso (φ C p.v903378),
      p.1 = Spec.map (inv (φ C p.v903378)) ≫ C.X.fromSpecResidueField p.v903378 :=
  w505069 C p

lemma w717917 (y : C.X) (h : Function.Surjective (φ C y)) : IsIso (φ C y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨RingHom.injective _, h⟩

def w452128 (y : C.X) (h : IsIso (φ C y)) : C.v294081 :=
  ⟨Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y, by
    rw [Category.assoc, ← w488375, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩

lemma w654136 (y : C.X) (h : IsIso (φ C y)) : (w452128 C y h).v903378 = y := by
  show C.X.fromSpecResidueField y
    ((Spec.map (inv (φ C y))) (IsLocalRing.closedPoint ↑(CommRingCat.of F))) = y
  exact Scheme.fromSpecResidueField_apply y _

lemma w184432 {y z : C.X} (h : y = z) (hy : IsIso (φ C y)) (hz : IsIso (φ C z)) :
    Spec.map (inv (φ C y)) ≫ C.X.fromSpecResidueField y =
      Spec.map (inv (φ C z)) ≫ C.X.fromSpecResidueField z := by
  subst h
  rfl

lemma w893190 : Function.Injective (v294081.v903378 (C := C)) := by
  intro p q h
  obtain ⟨hp, hp'⟩ := w717151 C p
  obtain ⟨hq, hq'⟩ := w717151 C q
  exact Subtype.ext ((hp' hp).trans ((w184432 C h hp hq).trans (hq' hq).symm))

end w036697

theorem w036697 : w018649 := by
  classical
  intro _ F _ P n
  refine ⟨w036697.w893190 P.C, ?_⟩
  constructor
  · rintro ⟨hcard, w795580⟩
    have hle : ∀ y ∈ P.Δ, (fun _ => 1) y ≤ P.C.hom.residueDegree y :=
      fun y hy => w036697.w296116 P.C y (P.closed y hy)
    have hsum : ∑ y ∈ P.Δ, (fun _ => 1) y = ∑ y ∈ P.Δ, P.C.hom.residueDegree y := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcard]
      exact w795580.symm
    have hiso : ∀ y : P.Δ, CategoryTheory.IsIso (w036697.φ P.C y.1) := fun y =>
      w036697.w717917 P.C _
        ((w036697.w921859 P.C _).mp
          ((Finset.sum_eq_sum_iff_of_le hle).mp hsum y.1 y.2).symm)
    let e : Fin n ≃ P.Δ := (finCongr hcard.symm).trans P.Δ.equivFin.symm
    refine ⟨fun i => w036697.w452128 P.C (e i).1 (hiso (e i)), ?_, ?_⟩
    · intro i j hij
      have := congrArg v294081.v903378 hij
      simp only [w036697.w654136] at this
      exact e.injective (Subtype.ext this)
    · ext y
      simp only [Finset.mem_coe, Set.mem_range, w036697.w654136]
      constructor
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact (e i).2
  · rintro ⟨y, hy, hΔ⟩
    have hinj : Function.Injective fun i => (y i).v903378 :=
      (w036697.w893190 P.C).comp hy
    have w870431 : P.Δ = Finset.univ.image (fun i => (y i).v903378) := by
      apply Finset.coe_injective
      rw [hΔ]
      simp
    have hcard : P.Δ.card = n := by
      rw [w870431, Finset.card_image_of_injective _ hinj]
      simp
    refine ⟨hcard, ?_⟩
    unfold Pair.v838020
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, hcard, smul_eq_mul, mul_one]
    intro z hz
    have hz' : z ∈ Set.range fun i => (y i).v903378 := by
      rw [← hΔ]
      exact hz
    obtain ⟨i, rfl⟩ := hz'
    obtain ⟨h1, -⟩ := w036697.w717151 P.C (y i)
    exact (w036697.w921859 P.C _).mpr
      ((CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp h1).2

end w439130.w285463
