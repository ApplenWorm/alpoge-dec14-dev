module
public import P.M88353
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.Lift
open Module Polynomial IntermediateField

namespace w831682

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem w688786 {l : ℕ} (σ : F ≃ₐ[E] F) (hl : l.Prime) (hd : finrank E F = l) (hσ : σ ≠ 1) :
    orderOf σ = l ∧ ∀ y : F, σ y = y → y ∈ Set.range (algebraMap E F) := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  set K := fixedField (Subgroup.zpowers σ) with hK
  have w345919 : finrank K F = orderOf σ := by
    rw [hK, finrank_fixedField_eq_card, Nat.card_zpowers]
  have w125541 := Module.finrank_mul_finrank E K F
  rw [w345919, hd] at w125541
  have hdvd : orderOf σ ∣ l := ⟨finrank E K, by rw [← w125541, mul_comm]⟩
  have w713276 : orderOf σ ≠ 1 := fun h => hσ (orderOf_eq_one_iff.mp h)
  have w472461 : orderOf σ = l := (hl.eq_one_or_self_of_dvd _ hdvd).resolve_left w713276
  refine ⟨w472461, fun y hy => ?_⟩
  have w152082 : finrank E K = 1 := by
    rw [w472461] at w125541
    exact Nat.eq_of_mul_eq_mul_right hl.pos (by rw [one_mul]; exact w125541)
  have hbot : K = ⊥ := finrank_eq_one_iff.mp w152082
  have w275887 : y ∈ K := by
    rw [hK, mem_fixedField_iff]
    intro τ hτ
    have w462571 : ∀ n : ℕ, (σ ^ n) y = y := by
      intro n
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
    exact w462571 n
  rw [hbot] at w275887
  exact mem_bot.mp w275887

end w831682

public theorem w429195 : w831682 := by
  intro E F _ _ _ _ _ _ l σ hl hd hσ
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  obtain ⟨w472461, hfix⟩ := w831682.w688786 σ hl hd hσ
  haveI : NeZero (l : w687479) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, w563269⟩ := IsAlgClosed.exists_root (cyclotomic l w687479) (degree_cyclotomic_pos l w687479 hl.pos).ne'
  have hζ : IsPrimitiveRoot ζ l := isRoot_cyclotomic_iff.mp w563269
  have w569504 : IsPrimitiveRoot (algebraMap w687479 E ζ) l := hζ.map_of_injective (algebraMap w687479 E).injective
  have w432456 : IsRoot (minpoly E σ.toLinearMap) (algebraMap w687479 E ζ) := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), w472461]
    simp [w569504.pow_eq_one]
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_of_isRoot w432456).exists_hasEigenvector
  have w401600 : σ z = algebraMap w687479 F ζ * z := by
    have h := hz.apply_eq_smul
    rw [AlgEquiv.toLinearMap_apply] at h
    rw [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have w333658 : z ≠ 0 := hz.2
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  refine ⟨ζ, z, hζ, w333658, w401600, ?_, ?_⟩
  · apply hfix
    rw [map_pow, w401600, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  · have w125541 := Module.finrank_mul_finrank E E⟮z⟯ F
    rw [hd] at w125541
    rcases hl.eq_one_or_self_of_dvd _ ⟨_, w125541.symm⟩ with h1 | hl'
    · exfalso
      have w811480 : z ∈ (⊥ : IntermediateField E F) := finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self E z
      obtain ⟨e, rfl⟩ := mem_bot.mp w811480
      rw [AlgEquiv.commutes] at w401600
      have h0 : (algebraMap w687479 F ζ - 1) * algebraMap E F e = 0 := by
        rw [sub_mul, ← w401600, one_mul, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · apply hζ1
        rw [sub_eq_zero, ← map_one (algebraMap w687479 F)] at h
        exact (algebraMap w687479 F).injective h
      · exact w333658 h
    · rw [hl'] at w125541
      exact finrank_eq_one_iff_eq_top.mp (Nat.eq_of_mul_eq_mul_left hl.pos (by rw [mul_one]; exact w125541))

end w439130.w611278.Dual.Lift
