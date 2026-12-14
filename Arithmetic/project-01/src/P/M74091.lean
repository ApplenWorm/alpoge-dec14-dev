import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w502981
open MvPolynomial
variable {k K ι κ : Type} [Field k] [Field K] [Algebra k K]

theorem w029846 (a : MvPolynomial ι k) (A : κ → MvPolynomial ι k) (G : MvPolynomial (ι ⊕ κ) k) : ∃ (N : ℕ) (H : MvPolynomial ι k), ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (q : κ → L),
    (∀ i, aeval z a * q i = aeval z (A i)) → aeval z H = aeval z a ^ N * aeval (Sum.elim z q) G := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ _ z q _ => by simp⟩
  | add G G' p p' =>
    obtain ⟨N, H, p⟩ := p
    obtain ⟨N', H', p'⟩ := p'
    refine ⟨N + N', a ^ N' * H + a ^ N * H', fun L _ _ z q h => ?_⟩
    simp only [map_add, map_mul, map_pow, p L z q h, p' L z q h]
    ring
  | mul_X G j p =>
    obtain ⟨N, H, p⟩ := p
    rcases j with j | j
    · exact ⟨N, H * X j, fun L _ _ z q h => by simp [p L z q h, mul_assoc]⟩
    · refine ⟨N + 1, H * A j, fun L _ _ z q h => ?_⟩
      simp only [map_mul, aeval_X, Sum.elim_inr, p L z q h, ← h j]
      ring
variable {z : ι → K} {P : MvPolynomial ι k} (h : RingHom.ker (aeval z : MvPolynomial ι k →ₐ[k] K) = Ideal.span {P})
include h
theorem w807418 {H : MvPolynomial ι k} (e : aeval z H = 0) {y : ι → k} (p : eval y P = 0) : eval y H = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (h.le e)
  rw [map_mul, p, zero_mul]
variable {a : MvPolynomial ι k} (a0 : aeval z a ≠ 0) (A : κ → MvPolynomial ι k) (G : MvPolynomial (ι ⊕ κ) k)
include a0
theorem v105279 (e : aeval (Sum.elim z fun i => aeval z (A i) / aeval z a) G = 0) {y : ι → k} {q : κ → k} (p : eval y P = 0 ∧ eval y a ≠ 0 ∧ ∀ i, eval y a * q i = eval y (A i)) :
    eval (Sum.elim y q) G = 0 := by
  obtain ⟨N, H, c⟩ := w029846 a A G
  have := w807418 h ((c K z _ fun i => mul_div_cancel₀ _ a0).trans (by rw [e, mul_zero])) p.1
  exact (mul_eq_zero.1 ((c k y q p.2.2).symm.trans this)).resolve_left (pow_ne_zero _ p.2.1)
theorem up [IsAlgClosed k] [Finite ι] (e : ∀ y q, (eval y P = 0 ∧ eval y a ≠ 0 ∧ ∀ i, eval y a * q i = eval y (A i)) → eval (Sum.elim y q) G = 0) :
    aeval (Sum.elim z fun i => aeval z (A i) / aeval z a) G = 0 := by
  obtain ⟨N, H, c⟩ := w029846 a A G
  have m : a * H ∈ (Ideal.span {P}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro y p
    rw [map_mul]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)
    have t : ∀ i, aeval y a * (aeval y (A i) / aeval y a) = aeval y (A i) := fun i => mul_div_cancel₀ _ n
    exact (c k y _ t).trans (mul_eq_zero_of_right _ (e y _ ⟨p P (Ideal.mem_span_singleton_self P), n, t⟩))
  rw [← h, (RingHom.ker_isPrime _).radical, RingHom.mem_ker, map_mul, c K z _ fun i => mul_div_cancel₀ _ a0] at m
  simpa [a0] using m
omit h a0
theorem v759039 (O : ValuationSubring K) (o : ∀ c, algebraMap k K c ∈ O) {x : κ → K} {γ : O.ValueGroup} (g : 1 ≤ γ) (l : ∀ i, O.valuation (x i) ≤ γ) {Q : MvPolynomial κ k} {b : ℕ}
    (d : Q.totalDegree ≤ b) : O.valuation (aeval x Q) ≤ γ ^ b := by
  rw [Q.as_sum, map_sum]
  refine O.valuation.map_sum_le fun m q => ?_
  rw [aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod (g := fun i => γ ^ m i) fun i _ => ?_).trans ?_)
  · rw [map_pow]
    exact pow_le_pow_left' (l i) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right' g ((le_totalDegree q).trans d)
end w258468.w502981
