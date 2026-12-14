module
public import P.M53833
public import P.M88073
public import P.M10661
public import P.M69908
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.M91192
public import P.M09806
public import P.M33805

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal

namespace w555590

theorem w936663 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra w687479 F] [Algebra w687479 Φ]
    [Algebra w687479 Ω] {g : ℕ} (i : F →ₐ[w687479] Φ) (l : Φ →ₐ[w687479] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : w204336 i (w578634 w l) x) : w204336 (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem w229057 {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end w555590

private theorem w836736 (hC : w905897.w814393) (hX : w555590.w205793)
    (hR : w555590.w881732) : w217625 := by
  intro _ w954525 w204204 w736285 F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u w728137 w239942 w667311 w437142 w440456 w559697 w546795
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun w239942 z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun w667311 z
  have hwl : v767183 s (w578634 w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨w229600, w789912⟩ := w437142
  obtain ⟨w268332, w236722⟩ := w440456
  have w075897 : w204336 e w (b ∘ w229600) := (w204204 F E Ω b e s w hw w559697).2.1 g w229600 w789912.w290733
  have w843468 := (w905897.w681010 E Ω (e : E →+* Ω) w g (b ∘ w229600) fun j => w789912.frame.mem j).1 w075897
  have w568790 : w204336 i₁ (w578634 w l) (c ∘ w268332) :=
    (w204204 F F Φ c i₁ s (w578634 w l) hwl w546795).2.1 g w268332 w236722.w290733
  have w474372 : w204336 (e.comp u) w ((l.comp c) ∘ w268332) := w239942 ▸ w555590.w936663 i₁ l w _ w568790
  have w242877 := (w905897.w681010 F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ w268332)
    fun j => w236722.frame.mem j).1 w474372
  have w043716 : w905897.w741080 w (Set.range ((e.comp u) : F →+* Ω)) ≤ w905897.w741080 w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have w472017 : v810589 s (w578634 w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → w687479, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := w559697 n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have w689457 : w919700 i₂ i₁ := Dual.w707955.w952600 _ _ _ _ _ _ _ _ w728137
  have w510345 : w392972 s g (w578634 (w578634 w l) i₂) := by
    have e2 : w578634 (w578634 w l) i₂ = w578634 w b := by
      rw [← w667311]
      rfl
    rw [e2]
    exact ⟨w229600, w789912⟩
  have w762077 := (w736285 F F Φ i₂ i₁ s (w578634 w l) hwl g w689457 w510345 w472017).1
  set S : Set Φ := i₂ '' {x | w578634 w l (i₂ x) ≤ 1} ∪ i₁ '' {x | w578634 w l (i₁ x) ≤ 1}
  have w007513 : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set w281968 : Subfield κ := w905897.w741080 w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField w281968 κ := IntermediateField.adjoin w281968 (Set.range (w905897.w915798 w ∘ b ∘ w229600))
  have w024332 : (Subfield.closure (Set.range (w905897.w915798 w ∘ b ∘ w229600)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin w281968 _)
  have hsub : Subfield.closure (w905897.w915798 w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact w555590.w229057 _ w281968 M w024332 (hC F Ω b s w g w229600 w789912 x ((h2 x) ▸ hx))
    · rw [h1]
      have w038119 : w905897.w915798 w (e (u x)) ∈ w281968 :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have w167360 : w905897.w915798 w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, w038119⟩
      exact isAlgebraic_algebraMap (⟨_, w167360⟩ : M)
  have w335391 : ∀ j, IsAlgebraic M ((w905897.w915798 w ∘ (l.comp c) ∘ w268332) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S w007513 w762077 (c (w268332 j)) (w236722.frame.mem j)))
  have w205169 := hX κ w281968 (w905897.w741080 w (Set.range (e : E →+* Ω))) g _ _ w043716 w242877 w843468 w335391
  have hG : w204336 e w ((l.comp c) ∘ w268332) :=
    (w905897.w681010 E Ω (e : E →+* Ω) w g ((l.comp c) ∘ w268332) fun j => w236722.frame.mem j).2 w205169
  exact w954525 F E Ω (l.comp c) e s w hw g w268332 ⟨w268332, w236722⟩ hG

public theorem w377620 : w217625 :=
  w836736 w905897.w734290 w555590.w149182 w555590.w920440

end w439130.w611278.w561494
