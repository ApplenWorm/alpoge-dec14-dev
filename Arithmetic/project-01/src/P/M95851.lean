import P.M00544
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.K
open MvPolynomial Module Set
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

theorem w357067.mul {z : ι → Ω} {D D' : ℕ} {a b : Ω} (h : w357067 k z D a) (h' : w357067 k z D' b) : w357067 k z (D + D') (a * b) := fun O o => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O o) (h' O o)
theorem w357067.mono {z : ι → Ω} {D D' : ℕ} {a : Ω} (h : w357067 k z D a) (e : D ≤ D') : w357067 k z D' a := fun O o =>
  (h O o).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem w318352 {O : ValuationSubring Ω} {p : Polynomial Ω} {a : Ω} {M} (e : p.eval a = 0)
    (h : ∀ i, O.valuation (p.coeff i) ≤ M) : O.valuation (p.leadingCoeff * a) ≤ M := by
  rcases le_or_gt (O.valuation a) 1 with h1 | h1
  · rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans (h _)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation a ^ p.natDegree) ?_ (pow_pos (one_pos.trans h1) _)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← e, neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right' h1.le (Finset.mem_range.1 hi))
theorem w876982 [CharZero k] [Fintype σ] (hT : 2 ≤ T) (hS : w943908 S T) {z : ι → Ω} (hz : Top S z) (e : σ → ι)
    (ha : ∀ i, w851393 k (z ∘ e) (z i)) {g : MvPolynomial ι k} (hg : g.totalDegree ≤ T) {a : Ω}
    (h : a = aeval z g ∨ a = (aeval z g)⁻¹) : ∃ r : MvPolynomial σ k, r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧
      aeval (z ∘ e) r ≠ 0 ∧ w357067 k (z ∘ e) (T ^ (2 * Fintype.card ι)) (aeval (z ∘ e) r * a) := by
  obtain ⟨J, -, w630743, w367541⟩ := v059528 (k := k) (z ∘ e) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨R, r1, r2, w080042⟩ := w869395 (by omega) hS (fun o : Option J => o.elim g fun j => X (e j)) (by
    rintro (_ | j); exacts [hg, (totalDegree_X _).trans_le (by omega)]) hz (by simp only [Option.elim_some, aeval_X]; exact w630743)
    fun i => by simp only [Option.elim_some, aeval_X]; exact (ha i).trans w367541
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial Ω, p ≠ 0 ∧ p.eval (aeval z g) = 0 ∧ ∀ i, ∃ r : MvPolynomial σ k,
      r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧ aeval (z ∘ e) r = p.coeff i := by
    refine ⟨(optionEquivLeft k J R).map (aeval fun j : J => (z ∘ e) j : _ →ₐ[k] Ω).toRingHom,
      (Polynomial.map_ne_zero_iff w630743).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 r1.ne_zero), Eq.trans ?_ ((w080042 R).2 dvd_rfl),
      fun i => ⟨rename (↑) ((optionEquivLeft k J R).coeff i), (totalDegree_rename_le _ _).trans
        ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (r2.trans (v049081 hT _))), by
          rw [aeval_rename, Polynomial.coeff_map]; rfl⟩⟩
    clear r1 r2 w080042
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X p o a =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, a]
      cases o <;> simp
  obtain ⟨p', q0, w087246, w105579⟩ : ∃ p' : Polynomial Ω, p' ≠ 0 ∧ p'.eval a = 0 ∧ ∀ i, ∃ j, p'.coeff i = p.coeff j := by
    by_cases h0 : a = aeval z g
    · exact ⟨p, p0, h0 ▸ p1, fun i => ⟨i, rfl⟩⟩
    · have h1 := h.resolve_left h0
      letI := invertibleOfNonzero (show aeval z g ≠ 0 from fun e => h0 (by rw [h1, e, inv_zero]))
      exact ⟨p.reverse, mt Polynomial.reverse_eq_zero.1 p0, h1 ▸ (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id Ω) _ p).2 p1,
        fun i => ⟨_, p.coeff_reverse i⟩⟩
  choose r d1 d2 using p2
  obtain ⟨j, hj⟩ := w105579 p'.natDegree
  refine ⟨r j, d1 j, by rw [d2, ← hj]; exact Polynomial.leadingCoeff_ne_zero.2 q0, fun O o => ?_⟩
  rw [d2, ← hj]
  refine w318352 w087246 fun i => ?_
  obtain ⟨l, hl⟩ := w105579 i
  rw [hl, ← d2]
  exact w578012 _ (d1 l) O o
theorem w223781 : w299484 := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 w080042 using fun o : Option ι => w876982 hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (v049081 hT _))
  have h : ∀ o : Option ι, w357067 w687479 (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((w578012 _ le_rfl).mul (w080042 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem w565991 : w008321 := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (v939934 (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨w179986 ξ, h.2⟩⟩⟩
theorem w006210 : w245507 := fun N => by
  obtain ⟨c, hc⟩ := w028583 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : w047994 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : w047994 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 hQ.1.1
      simp only [w780236, aeval_rename]
      by_cases i : v658437 (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (v013735.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q w087246 w105579 w358612 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => w087246 Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => w105579 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => w358612 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (w052834 hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, w087246, w105579, w358612⟩ := key .inl
  obtain ⟨q', w255098, w344523, w837314⟩ := key .inr
  refine ⟨q, q', w087246, w255098, w105579, w344523, fun a b h ha hb => ?_⟩
  haveI : (w001567 w687479 (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := w001567 w687479 (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := w955610.D.v779970 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => w358612 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => w837314 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := w780236.1 (le m)
    rwa [aeval_rename] at this
  · rwa [w780236, aeval_rename]
  · have := w780236.1 (le m)
    rwa [aeval_rename] at this
  · rwa [w780236, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(v013735.2 hQ).1, le⟩
theorem w702973 : w303248 := fun N Ω Ω' _ _ _ _ _ ξ w005195 η' i i' h => by
  obtain ⟨z, a, rfl, -⟩ := v710062 (z := Sum.elim w005195 η') .inl i' (Sum.forall.2 ⟨w179986 w005195, h⟩) i
  exact ⟨z ∘ .inr, by rwa [Sum.elim_comp_inl_inr]⟩

end
end w901613.K
