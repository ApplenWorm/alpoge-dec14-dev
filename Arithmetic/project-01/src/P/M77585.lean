import Mathlib
set_option autoImplicit false

namespace w675311.E.w933254
open Filter

theorem v072991 {Ω : Type} [Field Ω] {N : ℕ} {S : Set (Fin N → Ω)} (sp : ∀ l : Fin N → Ω, (∀ x ∈ S, ∑ i, l i * x i = 0) → l = 0) :
    ∃ P P' : Matrix (Fin N) (Fin N) Ω, P * P' = 1 ∧ ∀ i, P i ∈ S := by
  have top : Submodule.span Ω S = ⊤ := by
    by_contra h
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have := sp (fun i => f fun j => if i = j then 1 else 0) fun x hx => by
      have h1 : f x = 0 := hf (Submodule.subset_span hx)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1
    refine w085608 (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun i _ => smul_eq_zero.2 (.inr (congrFun this i))
  have := Submodule.exists_fun_fin_finrank_span_eq Ω S
  rw [top, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨P, m, -, li⟩ := this
  obtain ⟨P', e⟩ := ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of P)).1 li).exists_right_inv
  exact ⟨_, P', e, m⟩

open Polynomial in
theorem v454453 {K L : Type} [Field K] [Field L] [Algebra K L] {t : L} (h : IsIntegral K t) : ∃ T : Set K, T.Finite ∧ ∀ᶠ e in atTop,
    ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ algebraMap K L '' T) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ) := by
  obtain ⟨q, w097175, ev⟩ := h
  refine ⟨insert 0 (Set.range (-q).coeff), (-q).finite_range_coeff.insert _, (eventually_ge_atTop q.natDegree).mono fun e le =>
    ⟨fun k => algebraMap K L ((-q * X ^ (e + 1 - q.natDegree)).coeff k), fun k => ⟨_, ?_, rfl⟩, ?_⟩⟩
  · rw [coeff_mul_X_pow']
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  have m' := w097175.mul (monic_X_pow (e + 1 - q.natDegree))
  have d : (q * X ^ (e + 1 - q.natDegree)).natDegree = e + 1 := by
    rw [w097175.natDegree_mul (monic_X_pow _), natDegree_X_pow]
    omega
  have z : aeval t (q * X ^ (e + 1 - q.natDegree)) = 0 := by rw [map_mul, aeval_def, ev, zero_mul]
  rw [aeval_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, one_smul, Finset.sum_range] at z
  rw [eq_neg_of_add_eq_zero_right z, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp only [neg_mul, coeff_neg, map_neg, Algebra.smul_def]

open MvPolynomial in
theorem den {L ι : Type} [Field L] (y : ι → L) {T : Set (Subfield.closure (Set.range y))} (f : T.Finite) : ∃ P : MvPolynomial ι ℤ, aeval y P ≠ 0 ∧
    ∀ t ∈ T, ∃ Q : MvPolynomial ι ℤ, aeval y Q = aeval y P * t := by
  have c : Subring.closure (Set.range y) ≤ (aeval (R := ℤ) y).range.toSubring :=
    Subring.closure_le.2 (Set.range_subset_iff.2 fun i => ⟨X i, aeval_X _ _⟩)
  induction T, f using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert t T _ _ ih =>
    obtain ⟨P, p0, h⟩ := ih
    obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 t.2
    obtain ⟨A, rfl⟩ := c ha
    obtain ⟨B, rfl⟩ := c hb
    replace e : aeval y A / aeval y B = t := e
    by_cases z : aeval y B = 0
    · exact ⟨P, p0, Set.forall_mem_insert.2 ⟨⟨0, by rw [← e, z, div_zero, map_zero, mul_zero]⟩, h⟩⟩
    exact ⟨P * B, by rw [map_mul]; exact mul_ne_zero p0 z, Set.forall_mem_insert.2 ⟨⟨P * A, by rw [← e, map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ z]⟩,
      fun s m => (h s m).elim fun Q q => ⟨Q * B, by rw [map_mul, map_mul, q, mul_right_comm]⟩⟩⟩

end w675311.E.w933254
