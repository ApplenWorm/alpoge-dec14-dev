module
public import P.M88353

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra w687479 F]

private lemma w131115 {s : w267866} {v : Valuation F ℝ≥0} (w573381 : w399005 s v) (x : F) :
    ∃ a : w687479, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, w452736, -, hK⟩ := w573381.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n w452736), fun h => absurd h hx⟩⟩

private lemma w586269 {s : w267866} {v : Valuation F ℝ≥0} (w573381 : w399005 s v) {c e : w687479} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap w687479 F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap w687479 F e) + algebraMap w687479 F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [w573381.const]; exact he))

private lemma w732905 {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem w303546 : w880266 := by
  classical
  intro w768197 _ w886503 F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have w671926 : ∀ x : w687479, x ≠ 0 → algebraMap w687479 F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap w687479 F)).2 hx
  obtain ⟨a, ha, ha0⟩ := w131115 hP ψ
  have w485610 : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, w055743⟩ := w131115 hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap w687479 F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [w055743.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap w687479 F b, by rw [mul_div_cancel₀ _ (w671926 b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have w293929 : v (ψ / algebraMap w687479 F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have w978947 : v (algebraMap w687479 F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := w886503 F s v g T {u, ψ / algebraMap w687479 F a, algebraMap w687479 F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨w109143, w521805, hau⟩ := hS u (by simp)
  obtain ⟨a1, w226277, w350689⟩ := hS (ψ / algebraMap w687479 F a) (by simp)
  obtain ⟨a2, w532275, w158765⟩ := hS (algebraMap w687479 F a / ψ) (by simp)
  have h1 := w586269 hv' hc1.le w226277 w350689
  have h2 := w586269 hv' hc1.le w532275 w158765
  have w728137 : v' (ψ / algebraMap w687479 F a) * v' (algebraMap w687479 F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap w687479 F a * (algebraMap w687479 F a / ψ) = 1 by
      field_simp [w671926 a w485610, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := w732905 h1 h2 w728137
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 w485610)] at h3
    rw [h3, ha]
  have w825225 : s.v (b * w109143) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) w521805 : v (f - 1) * s.v w109143 ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * w109143) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact w825225.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * w109143) s.prime.pos
  have w532320 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * w109143) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ w532320
  refine ⟨v', _, k, hv', hfr, ?_, hψ', w532320, ?_⟩
  · have key := (w768197 w687479 F g (fun i => (T i - algebraMap w687479 F (t i)) / algebraMap w687479 F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap w687479 F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap w687479 F (t i)) / algebraMap w687479 F c) + algebraMap w687479 F (t i) := by
          rw [Algebra.smul_def]; field_simp [w671926 c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap w687479 F b * u := by linear_combination hwu
    have w344882 : algebraMap w687479 F k ^ s.p = algebraMap w687479 F (1 + b * w109143) := by rw [← map_pow, hk]
    have hK : algebraMap w687479 F (1 + b * w109143) ≠ 0 := w671926 _ hK0
    have : f / algebraMap w687479 F k ^ s.p - 1 =
        algebraMap w687479 F b * (u - algebraMap w687479 F w109143) / algebraMap w687479 F (1 + b * w109143) := by
      rw [w344882, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end w439130.w611278.Dual.Lift
