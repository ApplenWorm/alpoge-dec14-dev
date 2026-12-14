module
public import P.M26827
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace w439130.w843312
namespace w330185

open Polynomial

def w521910 {k : Type} [Field k] : Module.Basis Unit k[X] Ω[k[X]⁄k] :=
  (Module.Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm

theorem w959072 {k : Type} [Field k] (u : Unit) :
    w521910 (k := k) u = KaehlerDifferential.D k k[X] X := by
  simp [w521910, KaehlerDifferential.polynomialEquiv_symm]

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem v059528 (w592256 : Algebra.trdeg k K = 1) (t : K) (ht : Transcendental k t) :
    ∃ b : Module.Basis Unit K Ω[K⁄k], b () = KaehlerDifferential.D k K t := by
  let _ : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := (transcendental_iff_injective).1 ht
  let _ : Algebra (FractionRing k[X]) K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower k[X] (FractionRing k[X]) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c => (aeval_C t c).symm
  have : IsScalarTower k (FractionRing k[X]) K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]),
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hbasis : IsTranscendenceBasis k (fun _ : Unit => t) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff ()).2 ht) (by simp [w592256])
  have : Algebra.IsAlgebraic (FractionRing k[X]) K := by
    refine (hbasis.isAlgebraic_iff).2 fun _ => ?_
    have : t = algebraMap (FractionRing k[X]) K (algebraMap k[X] (FractionRing k[X]) X) := by
      rw [← IsScalarTower.algebraMap_apply]; exact (aeval_X t).symm
    rw [this]; exact isAlgebraic_algebraMap _
  have : Algebra.IsSeparable (FractionRing k[X]) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (FractionRing k[X]) K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (FractionRing k[X]) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale k[X] K := Algebra.FormallyEtale.comp k[X] (FractionRing k[X]) K
  refine ⟨(Algebra.TensorProduct.basis K w521910).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] K), ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, w959072,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  congr 1
  exact aeval_X t

end w330185

open w330185 in
theorem w206335 : w330185 := by
  intro k K _ _ _ _ hK t ht
  obtain ⟨b, hb⟩ := v059528 hK.trdeg t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp

end w439130.w843312
