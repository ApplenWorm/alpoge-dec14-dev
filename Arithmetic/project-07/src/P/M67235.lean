module
public import P.M62703
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

namespace w555947

section w410055
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (O : ValuationSubring L)

theorem w667350 (w976298 : ∀ c : Ω, algebraMap Ω L c ∈ O) {c : Ω} (hc : c ≠ 0) :
    O.valuation (algebraMap Ω L c) = 1 := by
  have h1 : O.valuation (algebraMap Ω L c) ≤ 1 := (O.valuation_le_one_iff _).mpr (w976298 c)
  have h2 : O.valuation (algebraMap Ω L c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).mpr (w976298 c⁻¹)
  have w713276 : algebraMap Ω L c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hpos : 0 < O.valuation (algebraMap Ω L c) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr w713276
  rw [map_inv₀, map_inv₀, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

theorem w245975 (w976298 : ∀ c : Ω, algebraMap Ω L c ∈ O) {t : L} (ht : 1 ≤ O.valuation t) {p : Polynomial Ω}
    {n : ℕ} (hp : p.natDegree ≤ n) : O.valuation (aeval t p) ≤ O.valuation t ^ n := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have h1 : O.valuation (algebraMap Ω L (p.coeff i)) ≤ 1 := (O.valuation_le_one_iff _).mpr (w976298 _)
  calc O.valuation (algebraMap Ω L (p.coeff i)) * O.valuation t ^ i ≤ 1 * O.valuation t ^ i :=
        mul_le_mul' h1 le_rfl
    _ ≤ O.valuation t ^ n := by
        rw [one_mul]; exact pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem w505242 (w976298 : ∀ c : Ω, algebraMap Ω L c ∈ O) {t : L} (ht : 1 < O.valuation t) {p : Polynomial Ω}
    (hp : p ≠ 0) : O.valuation (aeval t p) = O.valuation t ^ p.natDegree := by
  have hc := w667350 O w976298 (leadingCoeff_ne_zero.mpr hp)
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · have hp' : p = C p.leadingCoeff := by
      rw [leadingCoeff, h0]; exact eq_C_of_natDegree_eq_zero h0
    rw [h0, pow_zero]
    conv_lhs => rw [hp']
    rw [aeval_C, hc]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
    have hlead : O.valuation (aeval t (C p.leadingCoeff * X ^ p.natDegree)) = O.valuation t ^ p.natDegree := by
      rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hc, one_mul]
    have w220781 : O.valuation (aeval t p.eraseLead) < O.valuation (aeval t (C p.leadingCoeff * X ^ p.natDegree)) := by
      rw [hlead]
      calc O.valuation (aeval t p.eraseLead) ≤ O.valuation t ^ (p.natDegree - 1) :=
            w245975 O w976298 ht.le (eraseLead_natDegree_le p)
        _ < O.valuation t ^ p.natDegree := pow_lt_pow_right₀ ht (Nat.sub_lt hpos Nat.one_pos)
    rw [map_add, Valuation.map_add_eq_of_lt_right _ w220781, hlead]

theorem w765690 (w976298 : ∀ c : Ω, algebraMap Ω L c ∈ O) {t : L} (ht : 1 < O.valuation t) {p : Polynomial Ω}
    (hp : p ≠ 0) : aeval t p ≠ 0 := by
  intro h
  have := w505242 O w976298 ht hp
  rw [h, map_zero] at this
  exact pow_ne_zero _ (zero_lt_one.trans ht).ne' this.symm

theorem w399306 (w976298 : ∀ c : Ω, algebraMap Ω L c ∈ O) (δ : Derivation Ω L L) {t : L} (hδ : δ t = 1)
    (ht : 1 < O.valuation t) {p : Polynomial Ω} (hp : p ≠ 0) : t * δ (aeval t p) / aeval t p ∈ O := by
  rw [← O.valuation_le_one_iff, Derivation.map_aeval, hδ, smul_eq_mul, mul_one, map_div₀,
    w505242 O w976298 ht hp]
  have hpos : 0 < O.valuation t ^ p.natDegree := pow_pos (zero_lt_one.trans ht) _
  rw [div_le_one₀ hpos, map_mul]
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hn
  · rw [derivative_of_natDegree_zero h0, map_zero, map_zero, mul_zero]; exact zero_le
  · calc O.valuation t * O.valuation (aeval t (derivative p))
          ≤ O.valuation t * O.valuation t ^ (p.natDegree - 1) :=
          mul_le_mul' le_rfl (w245975 O w976298 ht.le (natDegree_derivative_le p))
      _ = O.valuation t ^ p.natDegree := by
          rw [← pow_succ', Nat.sub_add_cancel hn]

end w410055


section w674186
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] [Algebra (RatFunc Ω) L] [IsScalarTower Ω (RatFunc Ω) L]

theorem w864646 (p : Polynomial Ω) :
    algebraMap (RatFunc Ω) L (algebraMap (Polynomial Ω) (RatFunc Ω) p) =
      aeval (algebraMap (RatFunc Ω) L RatFunc.X) p := by
  rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem w832624 (O : ValuationSubring L) (w976298 : ∀ c : Ω, algebraMap Ω L c ∈ O)
    (δ : Derivation Ω L L) (hδ : δ (algebraMap (RatFunc Ω) L RatFunc.X) = 1)
    (ht : 1 < O.valuation (algebraMap (RatFunc Ω) L RatFunc.X)) (r : RatFunc Ω) :
    algebraMap (RatFunc Ω) L RatFunc.X * δ (algebraMap (RatFunc Ω) L r) / algebraMap (RatFunc Ω) L r ∈ O := by
  set t := algebraMap (RatFunc Ω) L RatFunc.X
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hnum : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hP := w765690 O w976298 ht hnum
  have hQ := w765690 O w976298 ht r.denom_ne_zero
  have hsplit : algebraMap (RatFunc Ω) L r = aeval t r.num / aeval t r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, w864646, w864646]
  have heq : t * δ (aeval t r.num / aeval t r.denom) / (aeval t r.num / aeval t r.denom) =
      t * δ (aeval t r.num) / aeval t r.num - t * δ (aeval t r.denom) / aeval t r.denom := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [hsplit, heq]
  exact O.sub_mem (w399306 O w976298 δ hδ ht hnum) (w399306 O w976298 δ hδ ht r.denom_ne_zero)

end w674186

section Extension
variable {L M : Type} [Field L] [Field M] (ι : L →+* M) (O : ValuationSubring L) (A : ValuationSubring M)

theorem w169858 (hA : ∀ x ∈ O, ι x ∈ A) {x : L} (hx : A.valuation (ι x) < 1) :
    O.valuation x < 1 := by
  by_contra h
  rw [not_lt] at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hpos : 0 < O.valuation x := zero_lt_one.trans_le h
  have hinv : O.valuation x⁻¹ ≤ 1 := by rw [map_inv₀, inv_le_one₀ hpos]; exact h
  have hmem := hA _ ((O.valuation_le_one_iff _).mp hinv)
  rw [← A.valuation_le_one_iff, map_inv₀, map_inv₀] at hmem
  have w842435 : 0 < A.valuation (ι x) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero ι).mpr hx0)
  rw [inv_le_one₀ w842435] at hmem
  exact (not_lt.mpr hmem) hx

end Extension

end w555947

open w555947 in
theorem w610380 : w555947 := by
  intro hAlg w922230 Ω L _ _ _ _ _ _ _ δ hδ O w976298 hinv f hf
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have : CharZero (RatFunc Ω) := charZero_of_injective_algebraMap (algebraMap Ω (RatFunc Ω)).injective
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  set t := algebraMap (RatFunc Ω) L RatFunc.X with w467053
  set ι := algebraMap L (AlgebraicClosure L) with w965666
  have w846707 : t ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have ht : 1 < O.valuation t := by
    have hpos : 0 < O.valuation t := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr w846707
    rwa [map_inv₀, inv_lt_one₀ hpos] at hinv
  obtain ⟨A, hA', hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp O.subtype)
  have hA : ∀ x ∈ O, ι x ∈ A := fun x hx => hA' ⟨x, hx⟩
  have w132991 : A.valuation (ι t⁻¹) < 1 := by
    have hmem : t⁻¹ ∈ O := (O.valuation_le_one_iff _).mp hinv.le
    refine lt_of_le_of_ne ((A.valuation_le_one_iff _).mpr (hA _ hmem)) fun h1 => ?_
    have hu : IsUnit ((ι.comp O.subtype).codRestrict A.toSubring hA' ⟨t⁻¹, hmem⟩) :=
      (A.valuation_eq_one_iff _).mpr h1
    have hu' : IsUnit (⟨t⁻¹, hmem⟩ : O) := hloc.map_nonunit _ hu
    exact (ne_of_lt hinv) ((O.valuation_eq_one_iff _).mp hu')
  obtain ⟨D, hD⟩ := w922230 L ((t • δ).restrictScalars ℚ)
  have w676863 : ∀ g : L, D (ι g) = ι (t * δ g) := fun g => hD g
  let φ : RatFunc Ω →ₐ[ℚ] AlgebraicClosure L := (ι.comp (algebraMap (RatFunc Ω) L)).toRatAlgHom
  have hq : ∀ q : ℚ, (q : AlgebraicClosure L) ∈ A := fun q => by
    have : (q : AlgebraicClosure L) = ι (algebraMap Ω L q) := by simp
    rw [this]; exact hA _ (w976298 _)
  have halg : IsAlgebraic φ.fieldRange (ι f) := by
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Ω) f
    let e : RatFunc Ω →+* φ.fieldRange :=
      (φ : RatFunc Ω →+* AlgebraicClosure L).codRestrict φ.fieldRange fun r => AlgHom.mem_fieldRange.mpr ⟨r, rfl⟩
    refine ⟨p.map e, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have hcomp : (algebraMap φ.fieldRange (AlgebraicClosure L)).comp e =
        ι.comp (algebraMap (RatFunc Ω) L) := by
      ext r; rfl
    rw [hcomp, ← Polynomial.hom_eval₂, ← aeval_def, hpf, map_zero]
  obtain ⟨Ξ, w625971, w943557⟩ := hAlg (AlgebraicClosure L) A hq φ.fieldRange (ι f) halg
  have hbound : ∀ g ∈ Ξ, w439130.V.v651840.w352120 A False D g := by
    intro g hg
    refine ⟨?_, fun h => h.elim⟩
    obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.mp (w625971 g hg)
    have hφ : φ r = ι (algebraMap (RatFunc Ω) L r) := rfl
    rw [hφ, w676863, ← map_div₀, A.valuation_le_one_iff]
    exact hA _ (w832624 O w976298 δ hδ ht r)
  have hf' : A.valuation (D (ι f) / ι f) ≤ 1 := (w943557 False D hbound).1
  rcases eq_or_ne f 0 with rfl | w029106
  · simp
  have hsplit : ι (δ f) = ι t⁻¹ * (D (ι f) / ι f) * ι f := by
    rw [w676863, ← map_div₀, ← map_mul, ← map_mul]
    congr 1
    field_simp
  apply w169858 ι O A hA
  rw [hsplit, map_mul, map_mul]
  calc A.valuation (ι t⁻¹) * A.valuation (D (ι f) / ι f) * A.valuation (ι f) ≤ A.valuation (ι t⁻¹) * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl hf') ((A.valuation_le_one_iff _).mpr (hA _ hf))
    _ < 1 := by rw [mul_one, mul_one]; exact w132991

end w439130.w843312
