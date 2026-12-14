module
public import P.M67380

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w579866

namespace w524318

private theorem w916673 {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
    (hO : ∀ c : L, algebraMap L K c ∈ O) {x : K} (hx : IsIntegral L x) : x ∈ O := by
  obtain ⟨p, w295639, hp⟩ := hx
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have w494166 : IsIntegral O x := ⟨p.map f, w295639.map f, by
    rw [Polynomial.eval₂_map, show (algebraMap O K).comp f = algebraMap L K from RingHom.ext fun _ => rfl]
    exact hp⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 w494166
  exact y.2

end w524318

open w524318 in
public theorem w059908 : w524318 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ b O hK hO z hz
  let _ : Algebra L L' := b.toAlgebra
  let _ : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun l => RingHom.congr_fun hK.1 l
  let _ : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  have _ : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have _ : IsScalarTower ℚ L L' := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ L') ((algebraMap L L').comp (algebraMap ℚ L))) q
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element L L'
  have w257143 : IsIntegral L (algebraMap L' K' θ) := (IsIntegral.of_finite L θ).algebraMap
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have w683302 : ∀ w : K', IsIntegral L w → IsIntegral O w := fun w ⟨p, w295639, hp⟩ =>
    ⟨p.map f, w295639.map f, by
      rw [Polynomial.eval₂_map, show (algebraMap O K').comp f = algebraMap L K' from RingHom.ext fun _ => rfl]
      exact hp⟩
  have hrange : ∀ l : L', algebraMap L' K' l ∈ IntermediateField.adjoin K {algebraMap L' K' θ} := by
    intro l
    have hl : l ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite L θ).isAlgebraic, hθ]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hl
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hl
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap K]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (Polynomial.aeval_mem_adjoin_singleton K _)
  have hE : IntermediateField.adjoin K {algebraMap L' K' θ} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top w
    refine (Subfield.closure_le (t := (IntermediateField.adjoin K {algebraMap L' K' θ}).toSubfield)).2 ?_ hw
    rintro _ (⟨l, rfl⟩ | ⟨c, rfl⟩)
    · exact hrange l
    · exact IntermediateField.algebraMap_mem _ c
  let B : PowerBasis K K' := (IntermediateField.adjoin.powerBasis w257143.tower_top).map
    ((IntermediateField.equivOfEq hE).trans IntermediateField.topEquiv)
  have w668981 : B.gen = algebraMap L' K' θ := by
    simp [B, IntermediateField.adjoin.powerBasis_gen]
  have _ : FiniteDimensional K K' := B.finite
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := O) K (B := B) (by rw [w668981]; exact w683302 _ w257143)
    (show IsIntegral O z from hz)
  have w579870 : Algebra.discr K B.basis ≠ 0 := Algebra.discr_not_zero_of_basis K B.basis
  have w718289 : IsIntegral L (Algebra.discr K B.basis) :=
    Algebra.discr_isIntegral K fun i => by rw [PowerBasis.coe_basis, w668981]; exact w257143.pow _
  have w184692 : (Algebra.discr K B.basis)⁻¹ ∈ O := w916673 O hO w718289.inv
  have h1 : Algebra.discr K B.basis • z ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) := by
    rw [w668981] at hmem
    have h : Algebra.discr K B.basis • z ∈ (Algebra.adjoin O {algebraMap L' K' θ}).toSubring := hmem
    rw [Algebra.adjoin_eq_ring_closure] at h
    refine Subring.closure_mono ?_ h
    rintro _ (⟨y, rfl⟩ | h)
    · exact Or.inl ⟨y, y.2, rfl⟩
    · exact Or.inr ⟨θ, (Set.mem_singleton_iff.1 h).symm⟩
  have h2 : algebraMap K K' (Algebra.discr K B.basis)⁻¹ ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) :=
    Subring.subset_closure (Or.inl ⟨_, w184692, rfl⟩)
  have hz' : z = algebraMap K K' (Algebra.discr K B.basis)⁻¹ * (Algebra.discr K B.basis • z) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w579870, map_one, one_mul]
  rw [hz']
  exact mul_mem h2 h1

end w439130.w611278.w561494.w579866
