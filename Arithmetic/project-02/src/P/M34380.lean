module
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

noncomputable section
namespace w387988.w430892.w939290
open MvPolynomial

private theorem w576021 {E σ : Type} [Field E] [Fintype σ]
    (O : ValuationSubring E) (e : σ → E) (he : ∀ i, e i ∈ O) (g : MvPolynomial σ O) :
    eval e (map O.subtype g) ∈ O ∧ ∃ Λ : σ → E, (∀ i, Λ i ∈ O) ∧ ∀ (γ : O.ValueGroup) (h : σ → E),
      γ ≤ 1 → (∀ i, O.valuation (h i) ≤ γ) →
      O.valuation (eval (e + h) (map O.subtype g) - eval e (map O.subtype g) - ∑ i, Λ i * h i)
        ≤ γ * γ := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a =>
    refine ⟨by simp, 0, fun _ => O.zero_mem, fun γ h _ _ => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨hp0, Λ, hΛ, hp⟩ := hp
    obtain ⟨w190203, M, hM, hq⟩ := hq
    refine ⟨by simpa using add_mem hp0 w190203, Λ + M, fun i => add_mem (hΛ i) (hM i),
      fun γ h hγ hh => ?_⟩
    have key : eval (e + h) (map O.subtype (p + q)) - eval e (map O.subtype (p + q))
          - ∑ i, (Λ + M) i * h i
        = (eval (e + h) (map O.subtype p) - eval e (map O.subtype p) - ∑ i, Λ i * h i)
          + (eval (e + h) (map O.subtype q) - eval e (map O.subtype q) - ∑ i, M i * h i) := by
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [key]
    exact (O.valuation.map_add _ _).trans (max_le (hp γ h hγ hh) (hq γ h hγ hh))
  | mul_X p i hp =>
    obtain ⟨hp0, Λ, hΛ, hp⟩ := hp
    refine ⟨by simpa using mul_mem hp0 (he i),
      fun j => e i * Λ j + if j = i then eval e (map O.subtype p) else 0, fun j => ?_,
      fun γ h hγ hh => ?_⟩
    · dsimp only
      split_ifs
      · exact add_mem (mul_mem (he i) (hΛ j)) hp0
      · simpa using mul_mem (he i) (hΛ j)
    · set a := eval e (map O.subtype p)
      set b := eval (e + h) (map O.subtype p)
      set δ := b - a - ∑ j, Λ j * h j
      have hsum : ∑ j, (e i * Λ j + if j = i then a else 0) * h j
          = e i * ∑ j, Λ j * h j + a * h i := by
        simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, mul_assoc]
      have key : eval (e + h) (map O.subtype (p * X i)) - eval e (map O.subtype (p * X i))
            - ∑ j, (e i * Λ j + if j = i then a else 0) * h j
          = e i * δ + (δ + ∑ j, Λ j * h j) * h i := by
        rw [hsum]; simp only [δ, a, b, map_mul, map_X, eval_mul, eval_X, Pi.add_apply]; ring
      have hδ : O.valuation δ ≤ γ * γ := hp γ h hγ hh
      have w083891 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
      have w800540 : O.valuation (∑ j, Λ j * h j) ≤ γ := by
        refine Valuation.map_sum_le _ fun j _ => ?_
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hΛ j))).trans (hh j)
      rw [key]
      refine (O.valuation.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (he i))).trans hδ
      · rw [map_mul]
        exact mul_le_mul' ((O.valuation.map_add _ _).trans (max_le (hδ.trans w083891) w800540)) (hh i)

theorem w243722 {E σ : Type} [Field E] [Fintype σ] (O : ValuationSubring E)
    (f : MvPolynomial σ E) (hf : ∀ m, f.coeff m ∈ O) (e : σ → E) (he : ∀ i, e i ∈ O) :
    ∃ Λ : σ → E, (∀ i, Λ i ∈ O) ∧ ∀ (γ : O.ValueGroup) (h : σ → E), γ ≤ 1 → (∀ i, O.valuation (h i) ≤ γ) →
      O.valuation (eval (e + h) f - eval e f - ∑ i, Λ i * h i) ≤ γ * γ := by
  obtain ⟨g, rfl⟩ : f ∈ Set.range (map O.subtype) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hf m⟩, rfl⟩
  exact (w576021 O e he g).2

end w387988.w430892.w939290
