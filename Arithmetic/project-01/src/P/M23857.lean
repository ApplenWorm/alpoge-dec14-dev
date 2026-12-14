module
public import P.M74184

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal

namespace w157590

theorem w546874 {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] {z : ι → A}
    (hz : AlgebraicIndependent R z) :
    LinearIndependent R fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap
    (LinearMap.ker_eq_bot.2 hz)
  convert h using 1
  funext d
  simp [MvPolynomial.aeval_monomial, Finsupp.prod]

variable {F Ω : Type} [Field F] [Algebra w687479 F] [Field Ω] [Algebra w687479 Ω]

theorem w367083 (f : F →ₐ[w687479] Ω) (L' : IntermediateField w687479 Ω)
    (hf : ∀ (n : ℕ) (x : Fin n → F), LinearIndependent w687479 x → LinearIndependent L' (f ∘ x))
    (A : Subalgebra w687479 Ω) (hA : ∀ a ∈ A, a ∈ L') {ι : Type} {z : ι → F}
    (hz : AlgebraicIndependent w687479 z) : AlgebraicIndependent A (f ∘ z) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have hmono := w546874 hz
  have hL : LinearIndependent L' (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hf s.card ((fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) ∘ Subtype.val ∘ s.equivFin.symm)
      (hmono.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 this
  rw [linearIndependent_iff'] at hL
  have hsum : ∑ d ∈ p.support, (⟨(p.coeff d : Ω), hA _ (p.coeff d).2⟩ : L') •
      (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) d = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Algebra.smul_def, map_prod, map_pow]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have h0 := congrArg Subtype.val (hL p.support _ hsum d hd)
    exact Subtype.ext h0
  · exact MvPolynomial.notMem_support_iff.1 hd

theorem w155741 {g : ℕ} (a : F →ₐ[w687479] Ω) (T : Fin g → F) (K0 : IntermediateField w687479 Ω)
    (hT : ∀ k, a (T k) ∈ K0) [FiniteDimensional (IntermediateField.adjoin w687479 (Set.range T)) F] (m : F) :
    IsIntegral K0 (a m) := by
  have hM : ∀ y ∈ IntermediateField.adjoin w687479 (Set.range T), a y ∈ K0 := by
    have hle : IntermediateField.adjoin w687479 (Set.range T) ≤ K0.comap a := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact hT k
    exact fun y hy => hle hy
  let ρ : IntermediateField.adjoin w687479 (Set.range T) →+* K0 :=
    { toFun := fun y => ⟨a (y : F), hM y y.2⟩
      map_one' := Subtype.ext (map_one a)
      map_mul' := fun y y' => Subtype.ext (map_mul a (y : F) y')
      map_zero' := Subtype.ext (map_zero a)
      map_add' := fun y y' => Subtype.ext (map_add a (y : F) y') }
  exact IsIntegral.map_of_comp_eq ρ (a : F →+* Ω) (RingHom.ext fun y => rfl) (IsIntegral.of_finite _ m)

theorem w886458 {g : ℕ} {ι : Type} [Fintype ι] (a : F →ₐ[w687479] Ω) (T : Fin g → F)
    (K0 : IntermediateField w687479 Ω) (hT : ∀ k, a (T k) ∈ K0)
    (β : Module.Basis ι (IntermediateField.adjoin w687479 (Set.range T)) F) (X : IntermediateField K0 Ω)
    (hX : ∀ k, a (β k) ∈ X) (m : F) : a m ∈ X := by
  have hle : IntermediateField.adjoin w687479 (Set.range T) ≤ K0.comap a := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact hT k
  rw [← β.sum_repr m, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Algebra.smul_def, map_mul]
  exact mul_mem (IntermediateField.algebraMap_mem X ⟨_, hle (β.repr m k).2⟩) (hX k)

public theorem w507948 : w440297 := by
  intro F E Ω _ _ _ _ _ _ a b g g' T T' w728137 hT hT'
  classical
  obtain ⟨_, hind, htop⟩ := w728137
  have hb : AlgebraicIndependent w687479 (b ∘ T') := hT'.1.map' (b : E →+* Ω).injective
  have hL : ∀ (n : ℕ) (x : Fin n → F), LinearIndependent w687479 x → LinearIndependent b.fieldRange (a ∘ x) := by
    intro n x hx
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have hq : (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› := Algebra.algebra_ext _ _ fun _ => rfl
    have h := hind n x (by rw [hq]; exact hx)
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro l hl i
    choose e he using fun j => AlgHom.mem_fieldRange.1 (l j).2
    have h0 := h e (by
      simp only [Function.comp_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hl ⊢
      simpa [he] using hl)
    exact Subtype.ext (by simp [← he i, h0 i])
  have ha : AlgebraicIndependent (Algebra.adjoin w687479 (Set.range (b ∘ T'))) (a ∘ T) :=
    w367083 a b.fieldRange hL _
      (fun y hy => Algebra.adjoin_le (S := b.fieldRange.toSubalgebra)
        (by rintro _ ⟨i, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨T' i, rfl⟩) hy) hT.1
  have happ : Fin.append (a ∘ T) (b ∘ T') = Sum.elim (a ∘ T) (b ∘ T') ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have w105903 : AlgebraicIndependent w687479 (Fin.append (a ∘ T) (b ∘ T')) := by
    rw [happ]
    exact (hb.sumElim ha).comp _ finSumFinEquiv.symm.injective
  refine ⟨w105903, ?_⟩
  set K0 := IntermediateField.adjoin w687479 (Set.range (Fin.append (a ∘ T) (b ∘ T')))
  have w639430 : ∀ k, a (T k) ∈ K0 := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd g' k, by simp⟩
  have w623420 : ∀ k, b (T' k) ∈ K0 := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd g k, by simp⟩
  haveI := hT.2
  haveI := hT'.2
  let w132389 := Module.finBasis (IntermediateField.adjoin w687479 (Set.range T)) F
  let w115793 := Module.finBasis (IntermediateField.adjoin w687479 (Set.range T')) E
  let S : Set Ω := Set.range (fun k => a (w132389 k)) ∪ Set.range (fun k => b (w115793 k))
  haveI : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have hint : ∀ z ∈ S, IsIntegral K0 z := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact w155741 a T K0 w639430 _
    · exact w155741 b T' K0 w623420 _
  set X := IntermediateField.adjoin K0 S
  haveI hX : FiniteDimensional K0 X := IntermediateField.finiteDimensional_adjoin hint
  have w394185 : X = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subfield.closure (Set.range (b : E →+* Ω) ∪ Set.range (a : F →+* Ω)) ≤
        (X.restrictScalars w687479).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact (IntermediateField.mem_restrictScalars w687479).2 (w886458 b T' K0 w623420 w115793 X
          (fun k => IntermediateField.subset_adjoin K0 S (Or.inr ⟨k, rfl⟩)) m)
      · exact (IntermediateField.mem_restrictScalars w687479).2 (w886458 a T K0 w639430 w132389 X
          (fun k => IntermediateField.subset_adjoin K0 S (Or.inl ⟨k, rfl⟩)) m)
    have hz : z ∈ Subfield.closure (Set.range (b : E →+* Ω) ∪ Set.range (a : F →+* Ω)) := by
      rw [htop]
      exact Subfield.mem_top z
    exact (IntermediateField.mem_restrictScalars w687479).1 (hle hz)
  rw [w394185] at hX
  exact (IntermediateField.topEquiv (F := K0) (E := Ω)).toLinearEquiv.finiteDimensional

end w157590
end w439130.w611278.w561494
