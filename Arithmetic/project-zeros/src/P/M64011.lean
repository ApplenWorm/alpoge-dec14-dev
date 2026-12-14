module

public import P.M51632
public import P.M62316
public import P.M29016
public import P.M18694
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace w920300.w930170.w243745

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w398005 (K' : Subgroup Gal(M/ℚ)) :
    w229611 (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem w911796 {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    w780900 H (1 : H →* ℂˣ) = w780900 H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem w506591 {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem w890971 (hR : w590000) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (w258296 (w780900 K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (w780900 K' (1 : K' →* ℂˣ) 1 + w780900 K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (w780900 K' (1 : K' →* ℂˣ) 1 - w780900 K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := w398005 K'
  have hind : w780900 K' (1 : K' →* ℂˣ) = w376962 (w229611 (IntermediateField.fixedField K') M)
      (w303974 (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← w911796 hsub]
    funext g
    simp only [w780900, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have w688553 : c.w340140.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v w573381
    obtain ⟨φ', τ', hφ', hτ'⟩ := w506591 (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 w573381 (MonoidHom.one_apply τ')
  have hch : w780900 (w229611 (IntermediateField.fixedField K') M)
      (w903081 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        w780900 K' (1 : K' →* ℂˣ) := by
    rw [show w903081 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact w911796 hsub
  obtain ⟨g1, g2⟩ := v335278.w218630 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [w688553, Nat.sub_zero, hch] at g1
  rw [w688553, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, v335278.w677200 _ hs, v335278.w298242 hs]

end w920300.w930170.w243745
