import P.M05224

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

namespace w363817

variable {F M : Type} [Field F] [Field M] [Algebra F M] {v : Valuation M ℝ≥0}

theorem v255836 (hD : w693082) (w573381 : w072862 F v) {σ : Type} [Fintype σ] {z : σ → M} (h0 : ∀ i, z i ≠ 0)
    (h : ∀ β : σ → ℤ, ∏ i, v (z i) ^ β i = 1 → β = 0) : AlgebraicIndependent F z := by
  have hl := (hD F M v w573381).1 (σ →₀ ℕ) (fun α => ∏ i, z i ^ α i)
    (fun α => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)) fun α α' e => by
      simp only [map_prod, map_pow] at e
      have := h (fun i => (α i : ℤ) - α' i) (by
        simp_rw [fun i => zpow_sub₀ ((map_ne_zero v).2 (h0 i)) (α i) (α' i), zpow_natCast]
        rw [Finset.prod_div_distrib, e]
        exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((map_ne_zero v).2 (h0 i))))
      ext i
      have := congrFun this i
      simp only [Pi.zero_apply] at this
      omega
  rw [algebraicIndependent_iff]
  intro p hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  simp_rw [← Algebra.smul_def] at hp
  ext α
  by_contra hn
  exact hn (linearIndependent_iff'.1 hl _ _ hp α (MvPolynomial.mem_support_iff.2 hn))

theorem v163401 [IsAlgClosed F] (hD : w693082) (w573381 : w072862 F v) {σ : Type} [Fintype σ] {x : σ → M} (h0 : ∀ i, x i ≠ 0)
    (h : ∀ β : σ → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) {u : M} (hu : IsAlgebraic (adjoin F (range x)) u)
    (h1 : v u ≤ 1) : ∃ c, v (u - algebraMap F M c) < 1 := by
  by_contra hn
  push Not at hn
  have hc : ∀ c, v (u - algebraMap F M c) = 1 := fun c =>
    le_antisymm ((v.map_sub _ _).trans (max_le h1 (w573381.v815630 c))) (hn c)
  have hp : ∀ p : Polynomial F, p ≠ 0 → v (Polynomial.aeval u p) = 1 := fun p hp => by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_mul, Polynomial.aeval_C,
      w573381 _ (Polynomial.leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
    refine Multiset.prod_eq_one fun t ht => ?_
    simp only [Multiset.map_map, Multiset.mem_map] at ht
    obtain ⟨c, -, rfl⟩ := ht
    simpa using hc c
  have ht : AlgebraicIndependent F fun _ : Unit => u := by
    rw [algebraicIndependent_unique_type_iff]
    rintro ⟨p, p0, e⟩
    simpa [e] using hp p p0
  have hT : w072862 (adjoin F (range fun _ : Unit => u)) v := by
    rw [range_const]
    rintro ⟨c, hc⟩ c0
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff F c).1 hc
    have hp0 : p ≠ 0 := fun e => c0 (Subtype.ext (by simp [e]))
    have w190203 : q ≠ 0 := fun e => c0 (Subtype.ext (by simp [e]))
    change v (_ / _) = 1
    rw [map_div₀, hp p hp0, hp q w190203, div_one]
  have hs := ht.sumElim (algebraicIndependent_adjoin_iff.1 (v255836 hD hT h0 h))
  have := (w822208 hs (range .inl) .inr Sum.inr_injective (by simp)).transcendental ()
  rw [← range_comp] at this
  exact this hu

end w363817

theorem w319606 : w471721 := by
  intro hD F M _ _ _ _ m x v ha w573381 h0 h
  refine ⟨fun u hu => w363817.v163401 hD w573381 h0 h (ha.1 u) hu.le, fun u hu => by_contra fun hn => ?_⟩
  push Not at hn
  have w961853 : v u ≠ 0 := (map_ne_zero v).2 hu
  have hi := w363817.v255836 hD w573381 (z := fun o : Option (Fin m) => o.elim u x) (by rintro (_ | i); exacts [hu, h0 i])
    fun β e => by
      rw [Fintype.prod_option] at e
      simp only [Option.elim] at e
      have h1 : β none = 0 := by
        obtain ⟨n, hb | hb⟩ := (β none).eq_nat_or_neg
        · by_contra w713276
          refine hn n (fun i => -β (some i)) (by omega) ?_
          simp_rw [zpow_neg, Finset.prod_inv_distrib]
          rw [hb, zpow_natCast] at e
          exact eq_inv_of_mul_eq_one_left e
        · by_contra w713276
          refine hn n (fun i => β (some i)) (by omega) ?_
          rwa [hb, zpow_neg, zpow_natCast, inv_mul_eq_one₀ (pow_ne_zero _ w961853)] at e
      rw [h1, zpow_zero, one_mul] at e
      funext o
      cases o with
      | none => exact h1
      | some i => exact congrFun (h _ e) i
  have := (w822208 hi (range some) (fun _ : Unit => none) (fun _ _ _ => rfl) (by simp)).transcendental ()
  rw [← range_comp] at this
  exact this (ha.1 u)

end w439130.w034418.v610620
