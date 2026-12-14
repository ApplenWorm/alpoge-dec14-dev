import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.C.w678560
open MvPolynomial Classical

theorem v236714 {Ω σ : Type} [Field Ω] (χ : MvPolynomial σ Ω) (c0 : χ ≠ 0) : ∃ s : Finset (MvPolynomial σ Ω), s.card ≤ χ.totalDegree ∧
    (∀ q ∈ s, Prime q ∧ q ∣ χ) ∧ ∀ P : Ideal (MvPolynomial σ Ω), P.IsPrime → χ ∈ P → ∃ q ∈ s, q ∈ P := by
  induction χ using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (c0 rfl).elim
  | h₂ x u => exact ⟨∅, Nat.zero_le _, fun _ m => (Finset.notMem_empty _ m).elim, fun P p m => (p.ne_top (P.eq_top_of_isUnit_mem m u)).elim⟩
  | h₃ a p a0 hp ih =>
    obtain ⟨s, s1, s2, w624511⟩ := ih a0
    have d : p.totalDegree ≠ 0 := fun z => by
      have e := totalDegree_eq_zero_iff_eq_C.1 z
      exact hp.not_unit (e ▸ (Ne.isUnit fun q : p.coeff 0 = 0 => hp.ne_zero (by rw [e, q, map_zero])).map C)
    refine ⟨insert p s, (Finset.card_insert_le _ _).trans ?_, fun q m => ?_, fun P h m => ?_⟩
    · rw [totalDegree_mul_of_isDomain hp.ne_zero a0]
      omega
    · rcases Finset.mem_insert.1 m with rfl | m
      exacts [⟨hp, dvd_mul_right _ _⟩, ⟨(s2 q m).1, (s2 q m).2.mul_left p⟩]
    · rcases h.mem_or_mem m with m | m
      · exact ⟨p, Finset.mem_insert_self _ _, m⟩
      · exact (w624511 P h m).imp fun q k => ⟨Finset.mem_insert_of_mem k.1, k.2⟩

theorem w915055 {K Ω σ : Type} [Field K] [Field Ω] (φ : K →+* Ω) (χ : MvPolynomial σ K) : ∃ F : Finset (Ideal (MvPolynomial σ Ω)),
    F.card ≤ χ.totalDegree ∧ (χ ≠ 0 → ∀ P ∈ (Ideal.span {map φ χ}).minimalPrimes, P ∈ F) := by
  by_cases c0 : χ = 0
  · exact ⟨∅, Nat.zero_le _, fun h => (h c0).elim⟩
  obtain ⟨s, s1, s2, w624511⟩ := v236714 (map φ χ) ((map_ne_zero_iff _ (map_injective φ φ.injective)).2 c0)
  refine ⟨s.image fun q => Ideal.span {q}, Finset.card_image_le.trans (s1.trans (Finset.sup_mono (support_map_subset _ _))), fun _ P h => ?_⟩
  obtain ⟨q, m, k⟩ := w624511 P h.1.1 (h.1.2 (Ideal.mem_span_singleton_self _))
  have l := (Ideal.span_singleton_le_iff_mem P).2 k
  exact Finset.mem_image.2 ⟨q, m, le_antisymm l (h.2 ⟨(Ideal.span_singleton_prime (s2 q m).1.ne_zero).2 (s2 q m).1,
    Ideal.span_singleton_le_span_singleton.2 (s2 q m).2⟩ l)⟩

theorem w020016 {K : Type} [Field K] (T : Finset K) (m c : ℕ) : ∃ A : Finset (MvPolynomial (Fin m) K), A.card ≤ T.card ^ (c + 1) ^ m ∧
    ∀ χ : MvPolynomial (Fin m) K, χ.totalDegree ≤ c → (∀ α, χ.coeff α ∈ T) → χ ∈ A := by
  let f := fun (χ : MvPolynomial (Fin m) K) (w : Fin m → Fin (c + 1)) => χ.coeff (Finsupp.equivFunOnFinite.symm fun i => (w i : ℕ))
  have inj : Set.InjOn f {χ | χ.totalDegree ≤ c} := fun χ h χ' h' e => MvPolynomial.ext _ _ fun α => by
    by_cases k : ∀ i, α i ≤ c
    · have := congrFun e fun i => ⟨α i, Nat.lt_succ_of_le (k i)⟩
      simpa only [f, Finsupp.equivFunOnFinite_symm_coe] using this
    · have z : ∀ p : MvPolynomial (Fin m) K, p.totalDegree ≤ c → p.coeff α = 0 := fun p l => not_not.1 fun q =>
        k fun i => (monomial_le_degreeOf i (mem_support_iff.2 q)).trans ((degreeOf_le_totalDegree p i).trans l)
      rw [z χ h, z χ' h']
  refine ⟨(Fintype.piFinset fun _ => T).image (Function.invFunOn f {χ | χ.totalDegree ≤ c}), Finset.card_image_le.trans_eq ?_, fun χ h k =>
    Finset.mem_image.2 ⟨f χ, Fintype.mem_piFinset.2 fun _ => k _, inj.leftInvOn_invFunOn h⟩⟩
  simp [Fintype.card_piFinset]

theorem v655071 {K Ω : Type} [Field K] [Field Ω] (φ : K →+* Ω) (T : Finset K) {m c r σ : ℕ} {u : ℝ} (u1 : 1 ≤ u) (hm : m ≤ σ) (hr : r ≤ σ)
    (hT : (T.card : ℝ) ≤ Real.exp (16 * r ^ 2 * ((c + 1) * u))) : ∃ F : Finset (Ideal (MvPolynomial (Fin m) Ω)),
      (F.card : ℝ) ≤ Real.exp ((16 * σ ^ 2 * (c + 1) * (c + 1) ^ σ + c : ℕ) * u) ∧ ∀ χ : MvPolynomial (Fin m) K, χ ≠ 0 → χ.totalDegree ≤ c →
        (∀ α, χ.coeff α ∈ T) → ∀ P ∈ (Ideal.span {map φ χ}).minimalPrimes, P ∈ F := by
  obtain ⟨A, a1, a2⟩ := w020016 T m c
  choose F f1 f2 using w915055 (σ := Fin m) φ
  refine ⟨(A.filter fun χ => χ.totalDegree ≤ c).biUnion F, ?_, fun χ c0 h k P p =>
    Finset.mem_biUnion.2 ⟨χ, Finset.mem_filter.2 ⟨a2 χ h k, h⟩, f2 χ c0 P p⟩⟩
  refine (Nat.cast_le.2 ((Finset.card_biUnion_le_card_mul _ _ c fun χ h => (f1 χ).trans (Finset.mem_filter.1 h).2).trans
    (Nat.mul_le_mul_right c ((Finset.card_filter_le _ _).trans a1)))).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, add_mul, Real.exp_add]
  refine mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) hT _).trans ?_) ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have : (c + 1) ^ m * (16 * r ^ 2 * (c + 1)) ≤ 16 * σ ^ 2 * (c + 1) * (c + 1) ^ σ := by
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2))) (Nat.pow_le_pow_right c.succ_pos hm)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (zero_le_one.trans u1))
    push_cast
    ring
  · have := Real.add_one_le_exp (c * u)
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
end w675311.C.w678560
