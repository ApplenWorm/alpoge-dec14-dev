module
public import P.M04201
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open Module IntermediateField MvPolynomial

namespace w202453

variable {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F] {a : L →+* w687479}
  {ψ : K →+* F} {g : ℕ} {x : Fin g → K}

theorem w303013 (w005232 : w475692 a ψ) (h : AlgebraicIndependent w687479 (ψ ∘ x)) :
    AlgebraicIndependent L x :=
  h.of_ringHom_of_comp_eq a ψ a.injective w005232.1.symm

theorem w652438 (w005232 : w475692 a ψ) {c : K} (hc : c ∈ adjoin L (Set.range x)) :
    ψ c ∈ adjoin w687479 (Set.range (ψ ∘ x)) := by
  letI : Algebra L w687479 := a.toAlgebra
  letI : Algebra L F := ((algebraMap w687479 F).comp a).toAlgebra
  haveI : IsScalarTower L w687479 F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w358817 : K →ₐ[L] F := { ψ with commutes' := fun l => RingHom.congr_fun w005232.1 l }
  have h1 : w358817 c ∈ (adjoin L (Set.range x)).map w358817 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (w358817 '' Set.range x) ≤ (adjoin w687479 (Set.range (ψ ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin w687479 _ ⟨j, rfl⟩
  exact h2 h1

theorem w993309 (w005232 : w475692 a ψ) (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin w687479 (Set.range (ψ ∘ x))) F := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin w687479 (Set.range (ψ ∘ x))
  let b := Module.finBasis K₀ K
  let f : K₀ →+* M := (ψ.comp (algebraMap K₀ K)).codRestrict M fun c => w652438 w005232 c.2
  have hint : ∀ i, IsIntegral M (ψ (b i)) := fun i =>
    IsIntegral.map_of_comp_eq f ψ (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (b i))
  let N := adjoin M (Set.range (ψ ∘ b))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap w687479 F) ∪ Set.range ψ) := w005232.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap w687479 F q, M.algebraMap_mem q⟩
    · rw [← b.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (b.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem w620050 (w005232 : w475692 a ψ) (hind : AlgebraicIndependent L x) {n : ℕ} {k : Fin n → K}
    (hk : LinearIndependent (adjoin L (Set.range x)) k) :
    LinearIndependent (adjoin w687479 (Set.range (ψ ∘ x))) (ψ ∘ k) := by
  classical
  letI : Algebra L w687479 := a.toAlgebra
  have w745081 : ∀ (N : ℕ) (e : Fin N → K), LinearIndependent L e → LinearIndependent w687479 (ψ ∘ e) := by
    have h := w005232.2.1
    have h₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have h₂ : (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [h₁, h₂] at h
    exact h
  have w724196 : ∀ P : Fin n → MvPolynomial (Fin g) w687479,
      ∑ i, aeval (ψ ∘ x) (P i) * ψ (k i) = 0 → ∀ i, P i = 0 := by
    intro P hP
    set S : Finset (Fin g →₀ ℕ) := Finset.univ.biUnion fun i => (P i).support
    let mono : (Fin g →₀ ℕ) → K := fun α => α.prod fun j m => x j ^ m
    let e : Fin n × S → K := fun p => mono p.2.1 * k p.1
    have hmono : ∀ α, ψ (mono α) = α.prod fun j m => (ψ ∘ x) j ^ m := fun α => by
      simp [mono, Finsupp.prod, map_prod, map_pow]
    have he : LinearIndependent L e := by
      rw [Fintype.linearIndependent_iff]
      intro l hl p
      let Q : Fin n → MvPolynomial (Fin g) L := fun i => ∑ α : S, monomial α.1 (l (i, α))
      have w996371 : ∀ i, aeval x (Q i) ∈ adjoin L (Set.range x) := fun i =>
        IntermediateField.algebra_adjoin_le_adjoin L _
          (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q i, rfl⟩)
      have hc := Fintype.linearIndependent_iff.mp hk (fun i => ⟨aeval x (Q i), w996371 i⟩) (by
        rw [← hl]
        simp only [Q, map_sum, aeval_monomial, Finset.sum_mul, Fintype.sum_prod_type, Algebra.smul_def,
          IntermediateField.algebraMap_apply, e, mono, mul_assoc])
      have hQ : Q p.1 = 0 := (algebraicIndependent_iff.mp hind) _ (congrArg Subtype.val (hc p.1))
      have h := congrArg (fun q => q.coeff p.2.1) hQ
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h
      rw [Finset.sum_eq_single p.2 (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
      exact h
    have w313463 : LinearIndependent w687479 (ψ ∘ e) := by
      let eq := Fintype.equivFin (Fin n × S)
      have h1 := (w745081 _ (e ∘ eq.symm) (he.comp _ eq.symm.injective)).comp _ eq.injective
      convert h1 using 1
      funext p
      simp
    have w354342 : ∀ i, aeval (ψ ∘ x) (P i) = ∑ α : S, algebraMap w687479 F ((P i).coeff α.1) * ψ (mono α.1) := by
      intro i
      rw [Finset.sum_coe_sort S (fun α => algebraMap w687479 F ((P i).coeff α) * ψ (mono α))]
      conv_lhs => rw [MvPolynomial.as_sum (P i)]
      rw [map_sum]
      rw [Finset.sum_subset (s₂ := S) (f := fun α => aeval (ψ ∘ x) (monomial α ((P i).coeff α)))
        (fun α hα => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hα⟩)
        (fun α _ hα => by rw [aeval_monomial, MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [aeval_monomial, hmono]
    have hz := Fintype.linearIndependent_iff.mp w313463 (fun p => (P p.1).coeff p.2.1) (by
      rw [← hP]
      simp only [w354342, Finset.sum_mul, Fintype.sum_prod_type, Function.comp_apply, e, map_mul,
        Algebra.smul_def, mul_assoc])
    intro i
    ext α
    show (P i).coeff α = 0
    by_cases hα : α ∈ S
    · exact hz (i, ⟨α, hα⟩)
    · exact MvPolynomial.notMem_support_iff.mp fun h => hα (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have w762077 : ∀ i, ∃ r ∈ Algebra.adjoin w687479 (Set.range (ψ ∘ x)), ∃ s ∈ Algebra.adjoin w687479 (Set.range (ψ ∘ x)),
      s ≠ 0 ∧ (m i : F) = r / s := by
    intro i
    obtain ⟨r, hr, s, hs, he⟩ := mem_adjoin_iff_div.mp (m i).2
    by_cases h0 : s = 0
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, h0, div_zero, zero_div]
    · exact ⟨r, hr, s, hs, h0, he⟩
  choose r hr s hs hs0 hrs using w762077
  set D := ∏ j, s j with w134855
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs0 j
  have hmem : ∀ i, D * (m i : F) ∈ Algebra.adjoin w687479 (Set.range (ψ ∘ x)) := by
    intro i
    have hsplit : D = s i * ∏ j ∈ Finset.univ.erase i, s j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have w107972 : D * (m i : F) = r i * ∏ j ∈ Finset.univ.erase i, s j := by
      rw [hrs i, hsplit]
      field_simp [hs0 i]
    rw [w107972]
    exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hs j)
  simp only [Algebra.adjoin_range_eq_range_aeval] at hmem
  choose P hP using fun i => (AlgHom.mem_range _).mp (hmem i)
  have hsum : ∑ i, aeval (ψ ∘ x) (P i) * ψ (k i) = 0 := by
    simp only [hP, mul_assoc, ← Finset.mul_sum]
    have hm' : ∑ i, (m i : F) * ψ (k i) = 0 := by
      simpa [Algebra.smul_def] using hm
    rw [hm', mul_zero]
  have h0 := hP i
  rw [w724196 P hsum i, map_zero] at h0
  exact Subtype.ext ((mul_eq_zero.mp h0.symm).resolve_left hD0)

theorem w910724 (w005232 : w475692 a ψ) (hind : AlgebraicIndependent L x)
    (hfin : FiniteDimensional (adjoin w687479 (Set.range (ψ ∘ x))) F) :
    FiniteDimensional (adjoin L (Set.range x)) K := by
  apply Module.rank_lt_aleph0_iff.mp
  refine lt_of_le_of_lt (rank_le (n := finrank (adjoin w687479 (Set.range (ψ ∘ x))) F) fun s hs => ?_)
    Cardinal.natCast_lt_aleph0
  have h := w620050 w005232 hind (hs.comp _ s.equivFin.symm.injective)
  simpa using h.fintype_card_le_finrank

end w202453

public theorem w509583 : w414689 := by
  intro w098618 L K F _ _ _ _ _ _ a ψ w005232 g φ x
  letI : Algebra L w687479 := a.toAlgebra
  have hc : w765773 (algebraMap L w687479) (algebraMap L K) (algebraMap w687479 F) ψ := w005232
  have hiff : v359387 L x ↔ v359387 w687479 (ψ ∘ x) := by
    constructor
    · rintro ⟨hind, hfin⟩
      exact ⟨w202453.w714308 hc hind, w202453.w993309 w005232 hfin⟩
    · rintro ⟨w105903, w539228⟩
      have hind := w202453.w303013 w005232 w105903
      exact ⟨hind, w202453.w910724 w005232 hind w539228⟩
  refine ⟨hiff, fun hx hφ σ => ?_⟩
  obtain ⟨⟨m, w171211, w978027⟩, -⟩ := (w098618 L K g).2 φ x hx hφ
  obtain ⟨m', hx', hf', ha'⟩ := w202453.w671730 hc m
  have hxf : (fun j => (m.coord j : K)) = x := funext w978027
  have e1 := ((w098618 L K g).1 m).2 (σ.comp a)
  rw [w171211, hxf] at e1
  have e2 := ((w098618 w687479 F g).1 m').2 σ
  have hxf' : (fun j => (m'.coord j : F)) = ψ ∘ x := by
    funext j
    rw [hx', w978027]
    rfl
  rw [hf', w171211, hxf'] at e2
  rw [e1, e2, ha']
  rfl

end w439130.w611278.Dual
