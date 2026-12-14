import Mathlib
set_option autoImplicit false

namespace w341306.w442963
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem ext (O : ValuationSubring K) : ∃ O' : ValuationSubring L, O'.comap (algebraMap K L) = O := by
  obtain ⟨A, h, l⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, le_antisymm (fun x m => (O.mem_or_inv_mem x).elim id fun i => ?_) fun x m => h ⟨x, m⟩⟩
  by_cases x0 : x = 0
  · rw [x0]; exact zero_mem _
  obtain ⟨y, e⟩ := (l.map_nonunit ⟨x⁻¹, i⟩ (IsUnit.of_mul_eq_one ⟨_, m⟩ (Subtype.ext (by simp [x0])))).exists_right_inv
  have e' : x⁻¹ * y.1 = 1 := congrArg Subtype.val e
  rw [(inv_mul_eq_one₀ x0).1 e']
  exact y.2

theorem pm (O : ValuationSubring L) (c : L) (M : Multiset L) (h : ∀ t ∈ M, t * c ∈ O) : (M.map fun t => -t).prod * c ^ M.card ∈ O := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons t M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', mul_mul_mul_comm, neg_mul, neg_mul]
    exact neg_mem (mul_mem (h t (Multiset.mem_cons_self _ _)) (ih fun t m => h t (Multiset.mem_cons_of_mem m)))

theorem norm [IsAlgClosed L] [Normal K L] {s : L} (s0 : s ≠ 0) : ∃ (M : Multiset L) (f : K), f ≠ 0 ∧ (∀ t ∈ M, ∃ σ : L ≃ₐ[K] L, σ s = t) ∧
    algebraMap K L f = -s * (M.map fun t => -t).prod := by
  have a : IsAlgebraic K s := Algebra.IsAlgebraic.isAlgebraic s
  have w097175 := (minpoly.monic a.isIntegral).map (algebraMap K L)
  obtain ⟨M, e⟩ := Multiset.exists_cons_of_mem ((mem_roots w097175.ne_zero).2 (show eval s _ = 0 by rw [eval_map_algebraMap, minpoly.aeval]))
  refine ⟨M, _, minpoly.coeff_zero_ne_zero a.isIntegral s0, fun t m => minpoly.exists_algEquiv_of_root' a ?_, ?_⟩
  · rw [← eval_map_algebraMap]
    exact (mem_roots w097175.ne_zero).1 (e ▸ Multiset.mem_cons_of_mem m)
  · rw [← coeff_map, coeff_zero_eq_eval_zero, (IsAlgClosed.splits _).eq_prod_roots_of_monic w097175, e, eval_multiset_prod]
    simp

end w341306.w442963
