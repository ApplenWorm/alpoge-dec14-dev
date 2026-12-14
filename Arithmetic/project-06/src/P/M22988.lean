module
public import P.M36394

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial NumberField
open w439130.v896959 (w168457)

namespace w906762

theorem w195207 {F : Type} [Field F] [NumberField F] : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, NumberField.house]

theorem w309591 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (w295639 : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, w295639.ne hi]
  · simp

theorem w140418 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end w906762

open w906762 in
theorem w609331 : w906762 := by
  intro σ μ _ κ mon w295639 w795580 F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← w309591 mon w295639 c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (w795580 b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [w309591 mon w295639 c b]
      exact hc b
    · push Not at ha
      rw [w140418 mon c a ha, w195207]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end w439130.v262029.w487073.w836271
