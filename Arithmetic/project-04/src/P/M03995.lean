import P.M32657

set_option autoImplicit false
namespace w258468.w553083
open MvPolynomial Set w803620
open w955610 (Over)
open w740347.w196953.J (w707046)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [DecidableEq σ] {O : ValuationSubring K} {y : σ → K} {D : σ → Derivation k K K} {π : K}
theorem w107538 (du : ∀ a b, D a (y b) = if a = b then 1 else 0) (a : σ) (p : MvPolynomial σ k) : D a (aeval y p) = aeval y (pderiv a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
  | add p q h h' => simp only [map_add, h, h']
  | mul_X p b h =>
    rw [map_mul, aeval_X, Derivation.leibniz, Derivation.leibniz, h, du, pderiv_X, Pi.single_apply]
    rcases eq_or_ne a b with rfl | n
    · simp
    · simp [n, n.symm]
theorem low {δ : Derivation k K K} (w374330 : w746031 δ O univ) (un : w369767 O π) {n : ℕ} {f : K} (h : O.valuation π ^ n ≤ O.valuation (δ f)) : O.valuation π ^ (n + 1) ≤ O.valuation f := by
  obtain ⟨p0, p1, w382937⟩ := un
  have v0 : 0 < O.valuation π := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 p0)
  have w613781 := (O.valuation_le_one_iff _).1 p1.le
  refine not_lt.1 fun c => ?_
  have m : f / π ^ (n + 1) / π ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, div_le_one₀ v0]
    exact w382937 _ (by rwa [map_div₀, map_pow, div_lt_one₀ (pow_pos v0 _)]))
  generalize e : f / π ^ (n + 1) / π = g at m
  obtain rfl : f = π ^ (n + 2) * g := by rw [← e]; field_simp; ring
  have e' : δ (π ^ (n + 2) * g) = π ^ n * (π * (π * δ g + (n + 2 : ℕ) * δ π * g)) := by
    rw [δ.leibniz, δ.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one]
    ring
  rw [e', map_mul, map_mul, map_pow] at h
  exact h.not_gt (mul_lt_of_lt_one_right (pow_pos v0 _) ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
    (add_mem (mul_mem w613781 (w374330 _ trivial m)) (mul_mem (mul_mem (natCast_mem O _) (w374330 _ trivial w613781)) m)))).trans_lt p1))
theorem v121985 [CharZero k] (w628036 : Over k O) (du : ∀ a b, D a (y b) = if a = b then 1 else 0) (w374330 : ∀ a, w746031 (D a) O univ) (un : w369767 O π) (n : ℕ) :
    ∀ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ n → O.valuation π ^ n ≤ O.valuation (aeval y p) := by
  have c0 : ∀ p ≠ (0 : MvPolynomial σ k), p.totalDegree = 0 → 1 ≤ O.valuation (aeval y p) := fun p p0 h => by
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have := (O.valuation_le_one_iff _).2 (w628036 (p.coeff 0)⁻¹)
    rw [h, aeval_C]
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 ((map_ne_zero _).2 fun z => p0 (by rw [h, z, map_zero]))))] at this
  induction n with
  | zero => exact fun p p0 h => (pow_zero _).trans_le (c0 p p0 (Nat.le_zero.1 h))
  | succ n ih =>
    intro p p0 h
    by_cases z : p.totalDegree = 0
    · exact (pow_le_one' un.2.1.le _).trans (c0 p p0 z)
    obtain ⟨m, q, a, e⟩ : ∃ m ∈ p.support, ∃ a, m a ≠ 0 := by simpa only [totalDegree_eq_zero_iff, not_forall, exists_prop] using z
    refine low (w374330 a) un (w107538 du a p ▸ ih _ (fun c => ?_) (Finset.sup_le fun s w => ?_))
    · have := coeff_pderiv (i := a) p (m - Finsupp.single a 1)
      rw [c, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero e))] at this
      exact mul_ne_zero (mem_support_iff.1 q) (Nat.cast_add_one_ne_zero _) this.symm
    · have := (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv (i := a) p s ▸ mem_support_iff.1 w)))).trans h
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
      exact Nat.le_of_succ_le_succ this
theorem w795022 [Fintype σ] {D' : σ → Derivation k K K} (yo : ∀ i, y i ∈ O) (w374330 : ∀ a, w746031 (D' a) O univ) (ch : ∀ u, w707046 D u = w707046 D y * w707046 D' u) (m : ℕ) (g : K) (γ : O.ValueGroup) :
    w588642 D O m g γ ↔ O.valuation g ≤ γ * O.valuation (w707046 D y) ^ m := ⟨fun ⟨u, uo, h⟩ => h.trans (mul_le_mul_right (pow_le_pow_left' (by
  rw [ch u, map_mul]
  refine mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)
  rw [w707046, Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => w374330 _ _ trivial (uo i))) m) γ), fun h => ⟨y, yo, h⟩⟩
end w258468.w553083
