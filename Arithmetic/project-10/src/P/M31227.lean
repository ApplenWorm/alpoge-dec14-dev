import P.M98518

noncomputable section
namespace w439130.D
open MvPolynomial

theorem w011755 {K σ : Type} [Field K] {w : σ → ℕ}
    {g : MvPolynomial σ K} {m : ℕ} (hg : g.IsWeightedHomogeneous w m) (e : ℕ) (d : MvPolynomial σ K) :
    weightedHomogeneousComponent w e (d * g) =
      (if m ≤ e then weightedHomogeneousComponent w (e - m) d else 0) * g := by
  induction d using MvPolynomial.induction_on' with
  | add d d' hd hd' => rw [add_mul, map_add, hd, hd']; split_ifs <;> simp [map_add, add_mul]
  | monomial a b =>
    have w295639 : (monomial a b : MvPolynomial σ K).IsWeightedHomogeneous w (Finsupp.weight w a) :=
      isWeightedHomogeneous_monomial w a b rfl
    have w728137 := w295639.mul hg
    by_cases he : e = Finsupp.weight w a + m
    · rw [he, w728137.weightedHomogeneousComponent_same, ite_eq_left (Nat.le_add_left m _), Nat.add_sub_cancel,
        w295639.weightedHomogeneousComponent_same]
    · rw [w728137.weightedHomogeneousComponent_ne e he]
      split_ifs with hm
      · rw [w295639.weightedHomogeneousComponent_ne (e - m) (by omega), zero_mul]
      · rw [zero_mul]

theorem w676780 : w057847 := by
  intro K _ σ ι _ w g eg P e hg hP hmem
  obtain ⟨d, hd⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  refine ⟨fun i => if eg i ≤ e then weightedHomogeneousComponent w (e - eg i) (d i) else 0, ?_, fun i => ⟨?_, ?_⟩⟩
  · calc P = weightedHomogeneousComponent w e P := hP.weightedHomogeneousComponent_same.symm
      _ = ∑ i, weightedHomogeneousComponent w e (d i * g i) := by rw [← hd, map_sum]
      _ = _ := Finset.sum_congr rfl fun i _ =>
          w011755 (hg i) e (d i)
  · dsimp only
    split_ifs
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact isWeightedHomogeneous_zero _ _ _
  · intro h
    dsimp only
    rw [ite_eq_right (by omega)]

end w439130.D
