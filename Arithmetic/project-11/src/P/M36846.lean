import Mathlib

noncomputable section
namespace w403962
open MvPolynomial

private theorem w011755 {K σ : Type} [Field K]
    {w : σ → ℕ} {g : MvPolynomial σ K} {m : ℕ} (hg : g.IsWeightedHomogeneous w m) (e : ℕ)
    (d : MvPolynomial σ K) :
    weightedHomogeneousComponent w e (d * g) =
      (if m ≤ e then weightedHomogeneousComponent w (e - m) d else 0) * g := by
  induction d using MvPolynomial.induction_on' with
  | add d d' hd hd' => rw [add_mul, map_add, hd, hd']; split_ifs <;> simp [add_mul]
  | monomial a b =>
    have w295639 : (monomial a b : MvPolynomial σ K).IsWeightedHomogeneous w (Finsupp.weight w a) :=
      isWeightedHomogeneous_monomial w a b rfl
    by_cases he : e = Finsupp.weight w a + m
    · rw [he, (w295639.mul hg).weightedHomogeneousComponent_same, ite_eq_left (Nat.le_add_left m _),
        Nat.add_sub_cancel, w295639.weightedHomogeneousComponent_same]
    · rw [(w295639.mul hg).weightedHomogeneousComponent_ne e he]
      split_ifs with hm
      · rw [w295639.weightedHomogeneousComponent_ne (e - m) (by omega), zero_mul]
      · rw [zero_mul]

theorem w644376 {K σ ι : Type} [Field K] [Fintype ι] (w : σ → ℕ)
    (g : ι → MvPolynomial σ K) (eg : ι → ℕ) {P : MvPolynomial σ K} {e : ℕ}
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (eg i)) (hP : P.IsWeightedHomogeneous w e)
    (hmem : P ∈ Ideal.span (Set.range g)) :
    ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧
      ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0) := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun i => if eg i ≤ e then weightedHomogeneousComponent w (e - eg i) (d i) else 0, ?_,
    fun i => ⟨?_, fun h => ite_eq_right (by omega)⟩⟩
  · rw [← hP.weightedHomogeneousComponent_same, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      w011755 (hg i) e (d i)
  · dsimp only
    split_ifs
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact isWeightedHomogeneous_zero _ _ _

end w403962

