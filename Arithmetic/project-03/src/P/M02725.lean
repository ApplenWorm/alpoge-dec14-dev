module
public import P.M01572

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

private theorem w762350 {F K ι : Type} [Field F] [Field K] [Algebra F K]
    [Finite ι] (s : ι → K) (b : ι) (hb : s b ≠ 0) :
    ∃ φ : Algebra.adjoin F (insert (s b)⁻¹ (Set.range s)) →ₐ[F] AlgebraicClosure F,
      φ ⟨s b, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b, rfl⟩)⟩ ≠ 0 := by
  set A := Algebra.adjoin F (insert (s b)⁻¹ (Set.range s))
  have hfin : (insert (s b)⁻¹ (Set.range s)).Finite := (Set.finite_range s).insert _
  have : Algebra.FiniteType F A := Algebra.FiniteType.adjoin_of_finite hfin
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType F (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F m) (Ideal.Quotient.mkₐ_surjective F m)
  have : Module.Finite F (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (A ⧸ m)
  have : IsTorsionFree F (A ⧸ m) :=
    isTorsionFree_iff_algebraMap_injective.mpr (algebraMap F (A ⧸ m)).injective
  have : Algebra.IsAlgebraic F (A ⧸ m) := Algebra.IsAlgebraic.of_finite F (A ⧸ m)
  set ψ := (IsAlgClosed.lift : (A ⧸ m) →ₐ[F] AlgebraicClosure F).comp (Ideal.Quotient.mkₐ F m)
  refine ⟨ψ, fun h => ?_⟩
  have hmul : (⟨s b, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b, rfl⟩)⟩ : A) *
      ⟨(s b)⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb)
  have := congrArg ψ hmul
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

private theorem w505343 {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
    (a : 𝓑.v185394) : 𝓑.s a ≠ 0 := by
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hd : 𝓑.dual a.1 ≠ 0 := by
    intro h
    have := 𝓑.w075722 a.1 a.1
    simp [h] at this
  exact mul_ne_zero (pow_ne_zero _ ht) hd

private theorem w881434 {F K ι : Type} [Field F] [Field K] [Algebra F K]
    {B : Type} [CommRing B] [Algebra F B] (A : Subalgebra F K) (s : ι → K) (hs : ∀ b, s b ∈ A)
    (φ : A →ₐ[F] B) (p : MvPolynomial ι F) (hp : MvPolynomial.aeval s p = 0) :
    MvPolynomial.aeval (fun b => φ ⟨s b, hs b⟩) p = 0 := by
  have h1 : MvPolynomial.aeval (fun b => (⟨s b, hs b⟩ : A)) p = 0 := by
    have := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (R := F) (fun b => (⟨s b, hs b⟩ : A)) A.val) p
    rw [AlgHom.comp_apply, show (fun i => A.val (⟨s i, hs i⟩ : A)) = s from rfl, hp] at this
    exact (map_eq_zero_iff A.val Subtype.val_injective).mp this
  have := DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := F) (fun b => (⟨s b, hs b⟩ : A)) φ) p
  rw [AlgHom.comp_apply, h1, map_zero] at this
  exact this.symm

theorem w085953 : w861429 := by
  intro _ _ G w293243 F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hP hN hE w713276 hD
  by_contra hcon
  push Not at hcon
  obtain ⟨b⟩ := w713276
  obtain ⟨φ, hφ⟩ := w762350 (F := F) 𝓑.s b (w505343 𝓑 b)
  have hs : ∀ a, 𝓑.s a ∈ Algebra.adjoin F (insert (𝓑.s b)⁻¹ (Set.range 𝓑.s)) :=
    fun a => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
  have w573381 := w293243 F K 𝓑 P₀ y g D₀ H q P z hS hP hN hE (fun a => φ ⟨𝓑.s a, hs a⟩)
    (fun e he D h₁ h₂ => w881434 _ 𝓑.s hs φ _ (hcon e he D h₁ h₂))
  exact hφ (congrFun w573381 b)

end w387988.w897473
