import P.M32806
set_option autoImplicit false

namespace w258468.w589727.C
open IntermediateField Set w803620
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem w628036 {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra.IsAlgebraic k F] (O : ValuationSubring K) : w927134 k O ↔ w927134 F O := by
  refine and_congr_right fun _ => ⟨fun h c => ?_, fun h c => IsScalarTower.algebraMap_apply k F K c ▸ h _⟩
  let _ : Algebra k O := ((algebraMap k K).codRestrict O h).toAlgebra
  have : IsScalarTower k O K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (((Algebra.IsIntegral.isIntegral (R := k) c).map (IsScalarTower.toAlgHom k F K)).tower_top (A := O))
  exact (show (y : K) = algebraMap F K c from e) ▸ y.2
theorem w220534 [CharZero k] (Q : Type) [Field Q] [Algebra Q k] (w733864 : v021549 Q k) (fg : v021549 k K) (fl : (algebraicClosure k K).FG) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra k F) (_ : Algebra F K) (_ : IsScalarTower k F K) (_ : Algebra Q F), v021549 Q F ∧ v021549 F K ∧ v775441 F K ∧
      (∀ (σ : Type) (y : σ → K), IsTranscendenceBasis k y ↔ IsTranscendenceBasis F y) ∧ ∀ O : ValuationSubring K, w927134 k O ↔ w927134 F O := by
  let a : Algebra Q (algebraicClosure k K) := ((algebraMap k _).comp (algebraMap Q k)).toAlgebra
  have : IsScalarTower Q k (algebraicClosure k K) := .of_algebraMap_eq' rfl
  have := fg_top_iff.1 w733864
  have := fg_top_iff.1 fg
  have := essFiniteType_iff.2 fl
  exact ⟨algebraicClosure k K, inferInstance, charZero_of_injective_algebraMap (algebraMap k _).injective, inferInstance, inferInstance, inferInstance, a,
    fg_top_iff.2 (.comp Q k _), fg_top_iff.2 (.of_comp k _ K), fun x h => ⟨⟨x, mem_algebraicClosure_iff.2 (h.restrictScalars k)⟩, rfl⟩,
    fun _ _ => Algebra.IsAlgebraic.isTranscendenceBasis_iff k _, w628036⟩
theorem v952775 (n : ℕ) : 2 * 2 ^ n * (3 * n * (2 * (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n))) ≤ 2 ^ (2 * (n + 2) ^ 2) := by
  have a : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have b : n.factorial ≤ (2 ^ n) ^ n := n.factorial_le_pow.trans (Nat.pow_le_pow_left a n)
  have c : 2 * 2 ^ n * 3 + 1 ≤ 2 ^ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  calc _ ≤ 2 * 2 ^ n * (2 ^ 2 * 2 ^ n * (2 * ((2 ^ n) ^ n * (2 * (2 ^ 2) ^ n) * (2 ^ 3 * 2 ^ n) ^ n))) := by gcongr <;> norm_num
    _ = 2 ^ (1 + n + (2 + n + (1 + (n * n + (1 + 2 * n) + (3 + n) * n)))) := by simp only [pow_add, pow_mul, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith)
theorem v224196 {U : Submodule k K} (f : U.FG) (g : w194778 k (U : Set K)) (t : ¬ Algebra.IsAlgebraic k K) : 1 < Module.finrank k U := by
  have := Module.Finite.iff_fg.2 f
  refine lt_of_not_ge fun h => t ⟨fun x => ?_⟩
  obtain ⟨v, w573381⟩ := finrank_le_one_iff.1 h
  refine mem_algebraicClosure_iff.1 ((g.ge.trans (adjoin_le_iff.2 ?_)) trivial)
  rintro _ ⟨a, u, b, w, rfl⟩
  obtain ⟨c, e⟩ := w573381 ⟨a, u⟩
  obtain ⟨d, e'⟩ := w573381 ⟨b, w⟩
  obtain rfl : c • (v : K) = a := congrArg Subtype.val e
  obtain rfl : d • (v : K) = b := congrArg Subtype.val e'
  rcases eq_or_ne (v : K) 0 with z | z
  · rw [z, smul_zero, zero_div]
    exact zero_mem (algebraicClosure k K)
  · rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_right _ _ z, ← map_div₀]
    exact (algebraicClosure k K).algebraMap_mem _
end w258468.w589727.C
