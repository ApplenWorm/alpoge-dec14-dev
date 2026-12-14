import P.M96061
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv

open scoped IntermediateField.algebraAdjoinAdjoin

namespace w439130.w733592.w259096

theorem w296823 (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

theorem w331487 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (S : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin k S) L := by
  have : CharZero (IntermediateField.adjoin k S) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have := w296823 (IntermediateField.adjoin k S) L
  have : Algebra.FormallySmooth (Algebra.adjoin k S) (IntermediateField.adjoin k S) :=
    .of_isLocalization (nonZeroDivisors _)
  exact .comp _ (IntermediateField.adjoin k S) _

noncomputable def w592720 {k L : Type} [Field k] [Field L] [Algebra k L] {p : ℕ}
    (τ : Fin p → L) (hτ : AlgebraicIndependent k τ) (a : Fin p) :
    Derivation k (Algebra.adjoin k (Set.range τ)) L :=
  Derivation.mk' ((MvPolynomial.aeval τ).toLinearMap ∘ₗ (MvPolynomial.pderiv a).toLinearMap ∘ₗ
      hτ.aevalEquiv.symm.toLinearEquiv.toLinearMap) (by
    intro x y
    obtain ⟨P, rfl⟩ := hτ.aevalEquiv.surjective x
    obtain ⟨Q, rfl⟩ := hτ.aevalEquiv.surjective y
    simp [Algebra.smul_def, hτ.algebraMap_aevalEquiv])

theorem w839144 {k L : Type} [Field k] [Field L] [Algebra k L] {p : ℕ}
    (τ : Fin p → L) (hτ : AlgebraicIndependent k τ) (a b : Fin p) :
    w592720 τ hτ a ⟨τ b, Algebra.subset_adjoin (Set.mem_range_self b)⟩ =
      if a = b then 1 else 0 := by
  have : (⟨τ b, Algebra.subset_adjoin (Set.mem_range_self b)⟩ : Algebra.adjoin k (Set.range τ)) =
      hτ.aevalEquiv (MvPolynomial.X b) := by
    ext; simp
  rw [this]
  simp [w592720, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]

theorem w183720 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] {p : ℕ}
    (τ : Fin p → L) (hτ : AlgebraicIndependent k τ) :
    ∃ D : Fin p → Derivation k L L, ∀ a b, D a (τ b) = if a = b then 1 else 0 := by
  set A := Algebra.adjoin k (Set.range τ)
  have := w331487 (k := k) (Set.range τ)
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k A L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A L x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨r, hr⟩ := (KaehlerDifferential.mapBaseChange k A L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨fun a => (((w592720 τ hτ a).liftKaehlerDifferential.liftBaseChange L) ∘ₗ r).compDer
    (KaehlerDifferential.D k L), fun a b => ?_⟩
  have hD : KaehlerDifferential.D k L (τ b) = KaehlerDifferential.mapBaseChange k A L
      (1 ⊗ₜ KaehlerDifferential.D k A ⟨τ b, Algebra.subset_adjoin (Set.mem_range_self b)⟩) := by
    simp [KaehlerDifferential.mapBaseChange_tmul]
  change (w592720 τ hτ a).liftKaehlerDifferential.liftBaseChange L
    (r (KaehlerDifferential.D k L (τ b))) = _
  rw [hD, ← LinearMap.comp_apply r, hr, LinearMap.id_apply, LinearMap.liftBaseChange_one_tmul,
    Derivation.liftKaehlerDifferential_comp_D, w839144]

end w439130.w733592.w259096
