module
public import P.M09392

@[expose] public section

noncomputable section

namespace w387988.w607049

open MvPolynomial

theorem w688115 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {ρ : K}
    (hρ : ¬ IsIntegral A ρ) :
    ∃ (s : ℕ) (T : Fin s → K) (q : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K))
      (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
      IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T ∧ Prime q ∧ 1 < v ρ ∧
      v (aeval T q) < 1 ∧
      (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K),
        ¬ q ∣ b ∧ x * aeval T b = aeval T a) ∧
      (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
      (∀ b ∈ B, v b ≤ 1) ∧ (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) ∧
      ∀ a ∈ A, a ∈ B := by
  classical
  obtain ⟨S, hS⟩ := hA
  set κ : IntermediateField ℚ K := ⊥
  have w001722 : A ≤ (Algebra.adjoin κ (S : Set K)).restrictScalars ℚ := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hx)
  have htop : IntermediateField.adjoin κ (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨p, hp, r, hr, rfl⟩ := hK x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (w001722 hp))
      (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (w001722 hr))
  have hfg : (⊤ : IntermediateField κ K).FG := ⟨S, htop⟩
  let w929034 : Subalgebra κ K :=
    { carrier := A
      mul_mem' := A.mul_mem
      add_mem' := A.add_mem
      algebraMap_mem' := fun r => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp r.2
        change (r : K) ∈ A
        rw [← hc]
        exact A.algebraMap_mem c }
  have w916862 : w929034.FG := by
    refine ⟨S, le_antisymm ?_ fun x hx => w001722 hx⟩
    rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ A
    rw [← hS]
    exact Algebra.subset_adjoin hx
  have w399864 : ¬ IsIntegral w929034 ρ := fun h =>
    hρ (w439130.V.w850248.w992303 (fun x hx => hx) h)
  obtain ⟨s, T, hT, w074880, w313956⟩ := w439130.V.w850248.w464224 K κ hfg w929034 w916862 ρ w399864
  obtain ⟨q, v, R, B, e, hq, w447984, w008990, hR, hB, hBe, w847921, hunit⟩ :=
    w439130.V.w850248.w850077 K κ hfg s T hT ρ w313956
  refine ⟨s, T, q, v, R, B, e, hT, hq, w447984, w008990, hR, hB, hBe, w847921, hunit, fun a ha => ?_⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    refine (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [map_one, mul_one]
    rfl
  exact (hB a).mpr (w439130.V.w850248.w992303 hsub (w074880 a ha))

end w387988.w607049
