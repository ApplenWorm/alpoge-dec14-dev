import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem w547104 {R : Type} [CommRing R] [IsDomain R] {c w109143 w975834 x0 w253539 w766109 w619415 w224699 w045498 : R}
    (hc : c ≠ 0) (h1 : c * w224699 = w975834 * x0) (h2 : c * w045498 = w975834 * w253539) (h3 : c * w766109 = w109143 * x0)
    (h4 : c * w619415 = w109143 * w253539) : w766109 * w045498 = w224699 * w619415 := by
  have h : c * c * (w766109 * w045498 - w224699 * w619415) = 0 := by
    linear_combination (c * w045498) * h3 + (w109143 * x0) * h2 - (c * w619415) * h1 - (w975834 * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem w632575 : w735172 := by
  intro w537204 A B _ _ _ _ δ hδ w713276 p _ w387345
  by_contra w264725
  push Not at w264725
  let w912200 := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B w912200 k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff w912200 p _).mpr (w264725 b))
  obtain ⟨d, d', u, f, w557112⟩ := w537204.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B w912200 :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := w912200) p.primeCompl
  have hbc : IsBaseChange w912200 (KaehlerDifferential.map A A B w912200) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B w912200
  have hsurj : Function.Surjective (Algebra.linearMap w912200 k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap w912200 k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap w912200 k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B w912200 := (φ.compDer (KaehlerDifferential.D A w912200)).compAlgebraMap B
  let Y : Derivation A B w912200 := (ψ.compDer (KaehlerDifferential.D A w912200)).compAlgebraMap B
  have hX : ∀ b, algebraMap w912200 k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A w912200 (algebraMap B w912200 b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B w912200, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap w912200 k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A w912200 (algebraMap B w912200 b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B w912200, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B w912200) :=
    IsLocalization.injective w912200 p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B w912200 (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have w766565 := fun g => w537204.cramer A B δ hδ w912200 X u0 g
  have w234395 := fun g => w537204.cramer A B δ hδ w912200 Y u0 g
  simp only [Algebra.smul_def] at w766565 w234395
  have key := w547104 hc (w766565 f) (w234395 f) (w766565 u) (w234395 u)
  apply w557112
  have := congrArg (algebraMap w912200 k) key
  simpa only [map_mul, hX, hY] using this

end w439130.w893729.Scheme
