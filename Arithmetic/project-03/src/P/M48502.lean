module
public import P.M53833
public import P.M82976
public import P.M44259

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E E' Ω Ω' : Type} [Field F] [Field E] [Field E'] [Field Ω] [Field Ω'] [Algebra w687479 F] [Algebra w687479 E]
  [Algebra w687479 E'] [Algebra w687479 Ω] [Algebra w687479 Ω'] {g : ℕ}

public theorem v650240 {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} : v873174 a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent w687479 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

public theorem v873174.comp {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} (h : v873174 a b) (k : E' →ₐ[w687479] E) :
    v873174 a (b.comp k) :=
  v650240.2 fun n x hx y e i => by simpa using v650240.1 h n x hx (k ∘ y) e i

public theorem v873174.v074346 {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} (l : Ω →ₐ[w687479] Ω')
    (h : v873174 (l.comp a) (l.comp b)) : v873174 a b :=
  v650240.2 fun n x hx y e => v650240.1 h n x hx y (by simpa using congrArg l e)

private theorem w923140 (hD : w603703) {c c' : F →ₐ[w687479] Ω} {e : E →ₐ[w687479] Ω} {T : Fin g → F}
    (hT : v359387 w687479 T) (p : w919700 c e) (top : adjoin w687479 (Set.range c' ∪ Set.range e) = ⊤) : v873174 c' e := by
  let _ := (e : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := w687479) (S := E) (A := Ω) fun c => (e.commutes c).symm
  have := hT.2
  have ind : AlgebraicIndependent E (c ∘ T) := algebraicIndependent_iff.2 fun P hP => by
    have li := w179223.w939762 c e p (w939704.w546874 hT.1)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
    exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (linearIndependent_iff'.1 li P.support P.coeff
      (by simpa [Algebra.smul_def] using hP) d (MvPolynomial.mem_support_iff.2 ne))
  let L := adjoin E (Set.range (c' ∘ T))
  have le : adjoin w687479 (Set.range T) ≤ (L.restrictScalars w687479).comap c' :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin E _ ⟨i, rfl⟩)
  have alg : Algebra.IsAlgebraic L Ω := ⟨fun y => by
    have hy : y ∈ adjoin w687479 (Set.range c' ∪ Set.range e) := top ▸ mem_top
    have w220534 : ∀ z, e z ∈ algebraicClosure L Ω := fun z => (algebraicClosure L Ω).algebraMap_mem (algebraMap E L z)
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact e.commutes z ▸ w220534 _
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := adjoin w687479 (Set.range T)) z).map_of_comp_eq
        (((c' : F →+* Ω).comp (algebraMap (adjoin w687479 (Set.range T)) F)).codRestrict L fun t => le t.2)
        (c' : F →+* Ω) rfl)
    · exact w220534 z⟩
  have := isAlgebraic_adjoin_iff_top.1 alg
  exact hD w687479 F E Ω c' g T inferInstance
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (c' ∘ T) ind.cardinalMk_le_trdeg).1

public theorem w212950 : w851518 := by
  intro _ hD hP F _ _ G _ g T E Ψ _ _ _ _ c e a hT p
  obtain ⟨d, top⟩ := ((hP F E).2 Ψ c e).2.1.1 p
  obtain ⟨c', e', d'⟩ := G.add c (e.comp a) (d.comp a)
  obtain ⟨ι, hι⟩ := G.neg
  have top' : adjoin w687479 (Set.range c' ∪ Set.range e) = ⊤ := by
    let L := adjoin w687479 (Set.range c' ∪ Set.range e)
    let c₁ : F →ₐ[w687479] L := c'.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    let e₁ : E →ₐ[w687479] L := e.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩)
    obtain ⟨b, hb, -⟩ := G.add c₁ ((e₁.comp a).comp ι) (.v074346 L.val (d'.comp ι))
    have eq : L.val.comp b = c := G.injective _ _ (by
      rw [← G.map_pt, hb, map_add, G.map_pt, G.map_pt, show L.val.comp c₁ = c' from rfl,
        show L.val.comp ((e₁.comp a).comp ι) = (e.comp a).comp ι from rfl, ← G.map_pt (e.comp a), hι, map_neg, G.map_pt,
        AlgHom.comp_id, e', add_neg_cancel_right])
    refine eq_top_iff.2 (top ▸ adjoin_le_iff.2 ?_)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [eq ▸ (b z).2, (e₁ z).2]
  have d₁ := w923140 hD hT p top'
  obtain ⟨l, l₁, l₂⟩ := ((hP F E).2 Ψ c' e).2.2 Ψ c e p d₁
  have w069986 : Function.Surjective l := fun y => by
    have : (⊤ : IntermediateField w687479 Ψ) ≤ l.fieldRange := top' ▸ adjoin_le_iff.2 (by
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c z, DFunLike.congr_fun l₁ z⟩, ⟨e z, DFunLike.congr_fun l₂ z⟩])
    exact this mem_top
  subst l₁
  exact ⟨.ofBijective l ⟨l.injective, w069986⟩, DFunLike.congr_fun l₂, ((hP F E).2 Ψ _ e).2.1.2 ⟨d₁, top'⟩, e'⟩

end w439130.w611278.w561494
