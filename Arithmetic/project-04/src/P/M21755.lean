import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w949994
open MvPolynomial Set
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w433986 (O : ValuationSubring K) (h : ∀ a, algebraMap k K a ∈ O) {ι : Type} {y : ι → K} {γ : O.ValueGroup} (hy : ∀ j, O.valuation (y j) ≤ γ) {z : K}
    (hz : z ∈ Submodule.span k (range y)) : O.valuation z ≤ γ := by
  induction hz using Submodule.span_induction with
  | mem x m => obtain ⟨j, rfl⟩ := m; exact hy j
  | zero => simp
  | add a b _ _ ha hb => exact O.valuation.map_add_le ha hb
  | smul c a _ ha =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h c))).trans ha

theorem drop [Infinite k] {m : ℕ} (y : Fin (m + 1) → K) (h : ¬ AlgebraicIndependent k y) : ∃ y' : Fin m → K, (∀ j, y' j ∈ Submodule.span k (range y)) ∧
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → ∀ γ, 1 ≤ γ → (∀ j, O.valuation (y' j) ≤ γ) → ∀ i, O.valuation (y i) ≤ γ := by
  classical
  obtain ⟨P, z, P0⟩ : ∃ P : MvPolynomial (Fin (m + 1)) k, aeval y P = 0 ∧ P ≠ 0 := by simpa [algebraicIndependent_iff] using h
  obtain ⟨c, c0, hc⟩ : ∃ c : Fin (m + 1) → k, c 0 ≠ 0 ∧ ∑ α ∈ P.support, P.coeff α * 0 ^ (P.totalDegree - ∑ j, α j) * ∏ j, c j ^ α j ≠ 0 := by
    obtain ⟨β, w841755, w779527⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 P0) fun α => α.sum fun _ e => e
    have q : ∑ α ∈ P.support, monomial α (P.coeff α * 0 ^ (P.totalDegree - ∑ j, α j)) ≠ 0 := fun e => by
      have := congrArg (·.coeff β) e
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', if_pos w841755] at this
      rw [totalDegree, w779527, Finsupp.sum_fintype _ _ (fun _ => rfl), Nat.sub_self, pow_zero, mul_one] at this
      exact mem_support_iff.1 w841755 this
    obtain ⟨c, hc⟩ := not_forall.1 fun e => mul_ne_zero (X_ne_zero 0) q (MvPolynomial.funext (q := 0) e)
    refine ⟨c, ?_⟩
    simpa only [map_mul, eval_X, map_zero, mul_eq_zero, not_or, map_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] using hc
  obtain ⟨t, ht⟩ : ∃ t, t = (c 0)⁻¹ • y 0 := ⟨_, rfl⟩
  refine ⟨fun j => y j.succ - c j.succ • t, fun j => sub_mem (Submodule.subset_span ⟨_, rfl⟩)
    (Submodule.smul_mem _ _ (ht ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))), fun O hO γ h1 hy => ?_⟩
  have hy' : ∀ j, O.valuation (y j - c j • t) ≤ γ := fun j => Fin.cases (by rw [ht, smul_inv_smul₀ c0, sub_self, map_zero]; exact zero_le) hy j
  have : O.valuation t ≤ γ := not_lt.1 fun l => hc <| by
    have p : 0 < O.valuation t := zero_le.trans_lt l
    have t0 : t ≠ 0 := (Valuation.pos_iff _).1 p
    have w942729 : ∀ x, O.valuation x ≤ γ → ∃ x' : O, (x' : K) = x / t ∧ IsLocalRing.residue O x' = 0 := fun x hx => by
      have : O.valuation (x / t) < 1 := by rw [map_div₀, div_lt_one₀ p]; exact hx.trans_lt l
      exact ⟨⟨_, (O.valuation_le_one_iff _).1 this.le⟩, rfl, (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 this)⟩
    obtain ⟨s, w410163, w398963⟩ := w942729 1 (by rwa [map_one])
    choose w w784294 w641249 using fun j => w942729 _ (hy' j)
    let φ : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
    have e : ∑ α ∈ P.support, φ (P.coeff α) * s ^ (P.totalDegree - ∑ j, α j) * ∏ j, (w j + φ (c j)) ^ α j = 0 := by
      refine Subtype.ext (show O.subtype _ = 0 from mul_left_cancel₀ (pow_ne_zero P.totalDegree t0) ?_)
      rw [mul_zero, ← z, aeval_def, eval₂_eq', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α m => ?_
      have d : ∑ j, α j ≤ P.totalDegree := (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree m)
      have a : ∀ j, O.subtype (w j + φ (c j)) = y j / t := fun j => by
        rw [map_add, show O.subtype (w j) = _ from w784294 j, show O.subtype (φ (c j)) = algebraMap k K (c j) from rfl, Algebra.smul_def]
        field_simp
        ring
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le d
      simp only [map_mul, map_pow, map_prod, a, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hu, Nat.add_sub_cancel_left]
      rw [show O.subtype s = _ from w410163, show O.subtype (φ (P.coeff α)) = algebraMap k K (P.coeff α) from rfl, pow_add, div_pow, one_pow]
      field_simp
    refine ((IsLocalRing.residue O).comp φ).injective ?_
    have := congrArg (IsLocalRing.residue O) e
    simpa only [map_sum, map_mul, map_pow, map_prod, map_add, w398963, w641249, zero_add, map_zero, RingHom.comp_apply] using this
  intro i
  rw [← sub_add_cancel (y i) (c i • t)]
  exact O.valuation.map_add_le (hy' i) (w433986 O hO (y := fun _ : Unit => t) (fun _ => this) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)))

theorem int (A : Subalgebra k K) (x : K) (h : ∀ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) → x ∈ O) : IsIntegral A x := by
  have : x ∈ (integralClosure (Subring.closure (A.toSubring : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 V.2
  rw [Subring.closure_eq] at this
  exact this

theorem w132868 [Infinite k] {ι : Type} [Fintype ι] (ξ : ι → K) : ∃ n ≤ Fintype.card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ Submodule.span k (range ξ)) ∧
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → ∀ γ, 1 ≤ γ → (∀ j, O.valuation (y j) ≤ γ) → ∀ i, O.valuation (ξ i) ≤ γ := by
  have : ∀ n (y : Fin n → K), ∃ n' ≤ n, ∃ y' : Fin n' → K, AlgebraicIndependent k y' ∧ (∀ i, y' i ∈ Submodule.span k (range y)) ∧
      ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → ∀ γ, 1 ≤ γ → (∀ j, O.valuation (y' j) ≤ γ) → ∀ i, O.valuation (y i) ≤ γ := fun n => by
    induction n with
    | zero => exact fun y => ⟨0, le_rfl, y, algebraicIndependent_empty_type, fun i => i.elim0, fun _ _ _ _ h => h⟩
    | succ n ih =>
      intro y
      by_cases h : AlgebraicIndependent k y
      · exact ⟨_, le_rfl, y, h, fun i => Submodule.subset_span ⟨i, rfl⟩, fun _ _ _ _ h => h⟩
      obtain ⟨y₁, a1, a2⟩ := drop y h
      obtain ⟨n', l, y', w747348, w583709, w462446⟩ := ih y₁
      exact ⟨n', l.trans n.le_succ, y', w747348, fun i => Submodule.span_le.2 (range_subset_iff.2 a1) (w583709 i), fun O hO γ h1 h => a2 O hO γ h1 (w462446 O hO γ h1 h)⟩
  obtain ⟨n, l, y, w747348, w583709, w462446⟩ := this _ (ξ ∘ (Fintype.equivFin ι).symm)
  refine ⟨n, l, y, w747348, fun i => Submodule.span_mono (range_comp_subset_range _ _) (w583709 i), fun O hO γ h1 h i => ?_⟩
  simpa using w462446 O hO γ h1 h (Fintype.equivFin ι i)

end w258468.w949994
