import Mathlib
set_option autoImplicit false

open Matrix

namespace w675311.w022088
variable {K : Type} [Field K] (O : ValuationSubring K) {p m : ℕ}

theorem v602423 : Nonempty (Algebra (AlgebraicClosure ℚ) ℂ) :=
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom.toAlgebra⟩

theorem v015178 {S : Type} (c : Fin p → S → K) (h : ∀ v : Fin p → K, (∀ s, ∑ a, v a * c a s = 0) → v = 0) :
    ∃ α : Fin p → S, (of fun a b => c a (α b)).det ≠ 0 := by
  have top : Submodule.span K (Set.range fun s a => c a s) = ⊤ := by
    by_contra n
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have z := h (fun a => f fun j => if a = j then 1 else 0) fun s => by
      have := hf (Submodule.subset_span ⟨s, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans this
    refine w085608 (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun a _ => (congrArg (x a • ·) (congrFun z a)).trans (smul_zero _)
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' K fun s a => c a s
  let e := (Module.Basis.mk li (sp.trans top).ge).indexEquiv (Pi.basisFun K (Fin p))
  exact ⟨a ∘ e.symm, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (li.comp _ e.symm.injective))).ne_zero⟩

theorem w641148 {S : Type} [Finite S] (c : Fin p → S → K) (h : ∀ v : Fin p → K, (∀ s, ∑ a, v a * c a s = 0) → v = 0) :
    ∃ α : Fin p → S, (of fun a b => c a (α b))⁻¹ * (of fun a b => c a (α b)) = 1 ∧
      ∀ s i, ∑ a, (of fun a b => c a (α b))⁻¹ i a * c a s ∈ O := by
  obtain ⟨α₀, h0⟩ := v015178 c h
  have : Nonempty (Fin p → S) := ⟨α₀⟩
  obtain ⟨α, hα⟩ := Finite.exists_max fun α : Fin p → S => O.valuation (of fun a b => c a (α b)).det
  have v0 : 0 < O.valuation (of fun a b => c a (α b)).det := (zero_lt_iff.2 ((map_ne_zero _).2 h0)).trans_le (hα α₀)
  have u : IsUnit (of fun a b => c a (α b)).det := ((map_ne_zero _).1 v0.ne').isUnit
  refine ⟨α, nonsing_inv_mul _ u, fun s i => (O.valuation_le_one_iff _).1 ?_⟩
  have e := congrFun (det_smul_inv_mulVec_eq_cramer _ (fun a => c a s) u) i
  have e' : (of fun a b => c a (α b)).updateCol i (fun a => c a s) = of fun a b => c a (Function.update α i s b) := by
    ext a b
    rw [updateCol_apply, of_apply, of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [cramer_apply, e'] at e
  have l := hα (Function.update α i s)
  rw [← e, Pi.smul_apply, smul_eq_mul, map_mul] at l
  exact le_of_mul_le_mul_left (l.trans_eq (mul_one _).symm) v0

theorem v308409 (N : Matrix (Fin p) (Fin p) K) (h : ∀ i j, N i j ∈ O) (d : O.valuation N.det = 1) :
    ∃ N' : Matrix (Fin p) (Fin p) K, N' * N = 1 ∧ ∀ i j, N' i j ∈ O := by
  obtain ⟨M, rfl⟩ : ∃ M : Matrix (Fin p) (Fin p) O, O.subtype.mapMatrix M = N := ⟨of fun i j => ⟨_, h i j⟩, rfl⟩
  rw [← RingHom.map_det] at d
  refine ⟨O.subtype.mapMatrix M⁻¹, ?_, fun i j => (M⁻¹ i j).2⟩
  rw [← map_mul, nonsing_inv_mul _ ((O.valuation_eq_one_iff _).2 d), map_one]

theorem v274435 (π : (Fin m → Fin p) → K) (x : K) (N M : Matrix (Fin p) (Fin p) K) (hN : ∀ i j, N i j ∈ O)
    (h : ∀ I : Fin m → Fin p, x * ∑ J, π J * ∏ t, M (I t) (J t) ∈ O) (I : Fin m → Fin p) :
    x * ∑ J, π J * ∏ t, (N * M) (I t) (J t) ∈ O := by
  have e : x * ∑ J, π J * ∏ t, (N * M) (I t) (J t) =
      ∑ I' : Fin m → Fin p, (∏ t, N (I t) (I' t)) * (x * ∑ J, π J * ∏ t, M (I' t) (J t)) := by
    simp only [mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact sum_mem fun I' _ => mul_mem (prod_mem fun t _ => hN _ _) (h I')

end w675311.w022088
