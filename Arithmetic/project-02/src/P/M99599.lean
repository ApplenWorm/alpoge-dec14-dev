import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w993960

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w137723 {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (hb : x b ≠ 0)
    (G : MvPolynomial (Fin (M + 1)) L) {n : ℕ} (hG : G.IsHomogeneous n) :
    aeval x G / x b ^ n = aeval (fun i => x i / x b) G := by
  rw [div_eq_iff (pow_ne_zero _ hb), aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hG.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hb)]

theorem w713358 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {σ : Type}
    (y : σ → K) (hy : ∀ i, y i ∈ O) (G : MvPolynomial σ L) : aeval y G ∈ O := by
  refine MvPolynomial.induction_on (motive := fun G => aeval y G ∈ O) G (fun a => ?_)
    (fun P Q hP hQ => ?_) (fun P i hP => ?_)
  · simpa using hL a
  · simpa using add_mem hP hQ
  · simpa using mul_mem hP (hy i)

theorem w003848 {X : w439130.V.w052580.v827334 L K} (Δ : w546665 X)
    (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {j : Fin Δ.count} {z : K}
    (h : Δ.w148481 O j z) :
    O.valuation z ≤ 1 := by
  obtain ⟨b, l, hb, w573381, -⟩ := h
  rw [w573381, w137723 X.x b (X.x_ne b) _ (Δ.homogeneous j l)]
  exact (O.valuation_le_one_iff _).2 (w713358 O hL _ hb _)

end w993960

theorem w993960 : w934115 := by
  intro L K _ _ _ p m O η
  refine ⟨fun ⟨t, c, z, hc, hz, hη⟩ => ?_, fun X Δ hL ⟨t, c, z, w501155, w833458, hc, hη⟩ => ?_⟩
  · refine ⟨t, fun a => c a * ∏ e, ∏ i, z a e i, z, fun a => mul_mem (hc a)
      (prod_mem fun e _ => prod_mem fun i _ => hz a e i), hη.trans (Finset.sum_congr rfl
        fun a _ => ?_)⟩
    by_cases h : ∏ e, ∏ i, z a e i = 0
    · obtain ⟨e, -, he⟩ := Finset.prod_eq_zero_iff.1 h
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 he
      have hw : V.w052580.w172914 L p (z a e) = 0 :=
        AlternatingMap.map_coord_zero _ i (by simp [hi])
      have ht : (PiTensorProduct.tprod K fun e => V.w052580.w172914 L p (z a e) :
          V.w052580.w187923 L K p m) = 0 :=
        MultilinearMap.map_coord_zero _ e hw
      rw [ht, smul_zero, smul_zero]
    · rw [mul_div_cancel_right₀ _ h]
  · refine ⟨t, c, z, fun a => ?_, hη⟩
    have h1 : ∏ e, ∏ i, O.valuation (z a e i) ^ (w501155 a e i).elim 0 Δ.weight ≤ 1 := by
      refine Finset.prod_le_one fun e _ => Finset.prod_le_one fun i _ => ?_
      have hl := w833458 a e i
      cases hlo : w501155 a e i with
      | none => simp
      | some j =>
        rw [hlo] at hl
        rcases hl with hq | ⟨hw, -⟩
        · exact pow_le_one'
            (_root_.w439130.w691679.w993960.w003848 Δ O hL hq) _
        · simp [hw]
    have h2 := (hc a).trans h1
    refine (O.valuation_le_one_iff _).1 ?_
    by_contra hn
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hn) Δ.w124439.ne'))

end w439130.w691679
