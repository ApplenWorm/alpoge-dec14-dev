import P.M93886
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w980710 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ w369295 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem w366339 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ w369295 v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem w343281 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ w369295 v x * w369295 v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ w369295 v x * w369295 v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (w980710 v x) (w980710 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (w366339 v x i) (w366339 v y i) (apply_nonneg v _) (w980710 v x)

private theorem w018110 {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (w369295 v x * w369295 v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (w343281 v y x))

theorem w930404 : w914527 := by
  intro K _ _ n q L x
  unfold w306717
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => w018110 v (L j) x

end w403962.w560503
