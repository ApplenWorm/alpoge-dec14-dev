import P.M06805

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

namespace v760493
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : v760493 F K g)

theorem w281753 (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.w069986), RingHom.mem_ker]

theorem w509576 (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem w438523 (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) : D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem w280025 : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V := ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.w509576 a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => D.w438523 (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_, fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (D.w509576 a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem w134871 : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem w791612 : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm (not_lt.1 fun h => D.w134871 ((D.w281753 _).2 h))

theorem w580842 : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.w236986.1.2 _ fun h => D.regular.1 (D.w438523 _ h)).imp_right And.left

theorem w152239 : Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.w236986.2.2 _ D.regular.1).imp_right And.left

theorem w733639 {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (D.w509576 a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w873326 (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := D.w438523 ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, D.w733639 hx'⟩ ⟨y, D.w733639 hy'⟩).symm ▸ add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, D.w733639 hx'⟩ ⟨y, D.w733639 hy'⟩).symm ▸ mul_mem (hx _) (hy _)

def w524674 : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => D.w733639 f.2

theorem w916673 {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq D.w524674 (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem w553080 (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := D.w524674.toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp D.w524674).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => D.w873326 _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def v308409 : D.V := ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, D.w791612, inv_one])⟩

theorem w356003 : D.ρ D.v308409 = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.w791612
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem _root_.w439130.w705092.Field.w053564 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : v760493 F K g := { D with
  φ := D.v308409
  regular := by
    rw [D.w356003, w053564, show D.v308409.1 = D.φ.1⁻¹ from rfl, w053564]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end v760493

end w439130.w705092.Field
