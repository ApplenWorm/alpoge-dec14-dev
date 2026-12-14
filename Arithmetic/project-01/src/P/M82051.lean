import Mathlib

noncomputable section
open Matrix MvPolynomial Function
namespace w675311.K.w424436
variable {L ι σ Λ : Type} [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ]
theorem v208596 {P T : Type} (s : Finset T) (W : T → P → ℝ) (z u : P → ℝ) (c e : ℝ) (hW : ∀ t ∈ s, (support (W t)).Finite) (hz : (support z).Finite) (hu : (support u).Finite)
    (h : ∀ p, c * ∑ t ∈ s, W t p + z p ≤ e * u p) : c * ∑ t ∈ s, ∑ᶠ p, W t p + ∑ᶠ p, z p ≤ e * ∑ᶠ p, u p := by
  obtain ⟨Q, q⟩ := ((s.finite_toSet.biUnion hW).union (hz.union hu)).exists_finset_coe
  rw [Finset.sum_congr rfl fun t m => finsum_eq_sum_of_support_subset (W t) (s := Q) fun p a => q.ge (.inl (Set.mem_biUnion (Finset.mem_coe.2 m) a)),
    finsum_eq_sum_of_support_subset z (s := Q) fun p a => q.ge (.inr (.inl a)), finsum_eq_sum_of_support_subset u (s := Q) fun p a => q.ge (.inr (.inr a)),
    Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => h p
theorem bound [CharZero L] {v : AbsoluteValue L ℝ} (w173738 : IsNonarchimedean v) (nat : ∀ n : ℕ, n ≠ 0 → v n = 1) {D : ℕ} {f : MvPolynomial σ ℚ} (h : f.IsHomogeneous D)
    {z : σ → L} {B : ℝ} (w277002 : 0 ≤ B) (b : ∀ I, v (z I) ≤ B) : v (aeval z f) ≤ B ^ D := by
  have n1 : ∀ n : ℕ, v n ≤ 1 := fun n => by
    rcases eq_or_ne n 0 with rfl | c
    · simp
    · exact (nat n c).le
  have w087246 : ∀ q : ℚ, v (algebraMap ℚ L q) ≤ 1 := fun q => by
    rw [eq_ratCast, Rat.cast_def, map_div₀, nat _ q.den_nz, div_one]
    obtain ⟨k, e | e⟩ := Int.eq_nat_or_neg q.num <;> simpa [e] using n1 k
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_induction _ (fun a => v a ≤ B ^ D) (fun a c x y => (w173738 a c).trans (max_le x y)) (v.map_zero.trans_le (pow_nonneg w277002 D)) fun α u => ?_
  have e : ∑ I, α I = D := by
    rw [← h (mem_support_iff.1 u), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [map_mul, map_prod, ← e, ← Finset.prod_pow_eq_pow_sum]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => v.nonneg _) (w087246 _)).trans
    (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun I _ => (map_pow v _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) (b I) _))
theorem v023688 {T : Type} (v : AbsoluteValue L ℝ) (s : Finset T) (x : T → L) (h : ∏ t ∈ s, x t ≠ 0) : Real.log (v (∏ t ∈ s, x t)) = ∑ t ∈ s, Real.log (v (x t)) := by
  rw [map_prod, Real.log_prod fun t m => v.ne_zero (Finset.prod_ne_zero_iff.1 h t m)]
theorem w683382 [DecidableEq Λ] {κ : ι → Λ} {b : Matrix ι ι L} (h : ∀ i j, κ i ≠ κ j → b i j = 0) : b.det = ∏ l ∈ Finset.univ.image κ, (b.toSquareBlock κ l).det := by
  classical
  let _ : LinearOrder Λ := linearOrderOfSTO WellOrderingRel
  exact BlockTriangular.det fun i j c => h i j c.ne'
theorem w881442 {n : ι → ℕ} {b : Matrix ι ι L} (h : ∀ i j, n i < n j → b i j = 0) : (of fun i j => if n i = n j then b i j else 0).det = b.det := by
  rw [← det_transpose b, BlockTriangular.det (b := n) (M := bᵀ) fun i j c => h j i c, w683382 (κ := n) (b := of fun i j => if n i = n j then b i j else 0) fun i j c => if_neg c]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← det_transpose]
  exact congrArg _ (Matrix.ext fun i j => if_pos (j.2.trans i.2.symm))
omit [DecidableEq ι] in
theorem v655071 [DecidableEq Λ] (κ : ι → Λ) (a : Λ → ℝ) (n : ι → ℕ) : ∑ t ∈ Finset.range (∑ j, n j), ∑ l ∈ Finset.univ.image fun j : {j // t < n j} => κ j,
    a l * Fintype.card {j : {j // t < n j} // κ j = l} = ∑ j, n j * a (κ j) := by
  have : ∀ t, ∑ l ∈ Finset.univ.image fun j : {j // t < n j} => κ j, a l * Fintype.card {j : {j // t < n j} // κ j = l} = ∑ j, if t < n j then a (κ j) else 0 := fun t => by
    rw [← Finset.sum_filter, Finset.sum_subtype (F := inferInstance) (p := fun j => t < n j) _ (by simp) fun j => a (κ j), Finset.sum_comp a fun j : {j // t < n j} => κ j]
    exact Finset.sum_congr rfl fun l _ => by rw [Fintype.card_subtype, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have l := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, show (Finset.range (∑ j, n j)).filter (· < n j) = Finset.range (n j) from Finset.ext fun t => by
    simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
end w675311.K.w424436
