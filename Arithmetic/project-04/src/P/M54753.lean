import Mathlib

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField

theorem w271831 {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (h : IsDiscreteValuationRing O) (f : K →+* L) :
    (∀ a, f a ∈ O) ∨ IsDiscreteValuationRing (O.comap f) := by
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨a, ha⟩ := not_forall.1 n
  let φ : O.comap f →+* O := RingHom.codRestrict (f.comp (O.comap f).subtype) O (fun x => x.2)
  have un : ∀ x : O.comap f, IsUnit (φ x) → IsUnit x := by
    intro x hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have e : f x.1 * y.1 = 1 := congrArg Subtype.val hy
    have x0 : x.1 ≠ 0 := fun z => by
      rw [z, map_zero, zero_mul] at e
      exact zero_ne_one e
    have m : x.1⁻¹ ∈ O.comap f := by
      rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_right e]
      exact y.2
    exact IsUnit.of_mul_eq_one ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ x0))
  have wf : WfDvdMonoid (O.comap f) := Subrelation.wf (q := DvdNotUnit) (r := InvImage DvdNotUnit φ) (by
    rintro x y ⟨x0, c, hc, rfl⟩
    refine ⟨fun z => x0 (Subtype.ext (f.injective ?_)), φ c, fun u => hc (un c u), map_mul φ x c⟩
    exact (congrArg Subtype.val z).trans (map_zero f).symm) (InvImage.wf φ wellFounded_dvdNotUnit)
  have w835813 : IsPrincipalIdealRing (O.comap f) := ((IsBezout.TFAE (R := O.comap f)).out 4 2).1 wf
  have a0 : a ≠ 0 := by
    rintro rfl
    exact ha (by rw [map_zero]; exact zero_mem O)
  have m : a⁻¹ ∈ O.comap f := ((O.comap f).mem_or_inv_mem a).resolve_left ha
  refine ⟨fun z => ?_⟩
  have nu : (⟨a⁻¹, m⟩ : O.comap f) ∈ IsLocalRing.maximalIdeal (O.comap f) := by
    intro u
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have e : a⁻¹ * y.1 = 1 := congrArg Subtype.val hy
    have e' : y.1 = a := by rw [eq_inv_of_mul_eq_one_right e, inv_inv]
    exact ha (e' ▸ y.2)
  rw [z, Ideal.mem_bot] at nu
  exact inv_ne_zero a0 (congrArg Subtype.val nu)

theorem w012919 {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] [Algebra k K] (j : K →ₐ[k] L) (z : σ → K) (h : Algebra.IsAlgebraic (adjoin k (Set.range z)) K)
    (h' : Algebra.IsAlgebraic (adjoin F (Set.range j)) L) : Algebra.IsAlgebraic (adjoin F (Set.range (j ∘ z))) L := by
  let E := adjoin F (Set.range (j ∘ z))
  have l1 : adjoin k (Set.range z) ≤ (E.restrictScalars k).comap j := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin F _ ⟨i, rfl⟩)
  let ψ : adjoin k (Set.range z) →+* E :=
    RingHom.codRestrict ((j : K →+* L).comp (algebraMap (adjoin k (Set.range z)) K)) E fun x => l1 x.2
  have w079641 : adjoin F (Set.range j) ≤ (algebraicClosure E L).restrictScalars F := adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    exact mem_algebraicClosure_iff.2 ((h.isAlgebraic a).ringHom_of_comp_eq ψ (j : K →+* L) ψ.injective rfl))
  let χ : adjoin F (Set.range j) →+* algebraicClosure E L :=
    RingHom.codRestrict (algebraMap (adjoin F (Set.range j)) L) _ fun x => w079641 x.2
  refine ⟨fun x => ?_⟩
  have a : IsAlgebraic (algebraicClosure E L) x := (h'.isAlgebraic x).ringHom_of_comp_eq χ (RingHom.id L) χ.injective rfl
  exact a.restrictScalars E

theorem w163539 {F L σ : Type} [Field F] [Field L] [Algebra F L] [Finite σ] (x : σ → L)
    (h : Algebra.IsAlgebraic (adjoin F (Set.range x)) L) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → L), IsTranscendenceBasis F y := by
  have := isAlgebraic_adjoin_iff_top.1 h
  obtain ⟨t, s, b⟩ := exists_isTranscendenceBasis_subset (R := F) (Set.range x)
  exact ⟨t, ((Set.finite_range x).subset s).fintype, _, b⟩

end w803620.w695254
