module
public import P.M31310
public import P.M28587
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace w466598

variable (P : w466598 g M)

private theorem w621684 (a : w935068 g M) : w131093 M a ∈ w407475 g M :=
  Subalgebra.mem_map.mpr ⟨w252331 M a, w343485 M a, rfl⟩

private theorem w343029 (p : MvPolynomial (w935068 g M) ℤ) :
    eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M) p ∈ w407475 g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (w621684 a)

private theorem w708864 (i : P.v185394) : IsIntegral (w407475 g M) (P.w763552 i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨w131093 M a, w621684 a⟩ : w407475 g M))
  | inr y =>
    obtain ⟨q, hq, w190203⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (w951984 g)) (w131093 M)).codRestrict (w407475 g M)
      w343029
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact w190203

private theorem w896948 (G : MvPolynomial P.v185394 ℤ) : aeval P.w763552 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem w403355 : w407475 g M ≤ P.ring := P.w362094

end w466598

theorem w466598.w014025 (w592256 : w555918 g M) (P : w466598 g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (w594081 g) := by
  set S := w407475 g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (w034115 g) (w951984 g)) :=
    IsFractionRing.injective (w034115 g) (w951984 g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (w666587 g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.w403355).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] w951984 g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (w951984 g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.w708864)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact w592256

theorem w466598.w781881 (w592256 : w555918 g M) (P : w466598 g M) :
    Algebra.trdeg ℤ (MvPolynomial P.v185394 ℤ ⧸ P.v714870) ≤ Fintype.card (w594081 g) := by
  refine (ciSup_le' fun s => ?_).trans (P.w014025 w592256)
  let f : (MvPolynomial P.v185394 ℤ ⧸ P.v714870) →ₐ[ℤ] w951984 g :=
    Ideal.kerLiftAlg (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.v185394 ℤ ⧸ P.v714870 := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.w896948 G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end w439130.w611278
