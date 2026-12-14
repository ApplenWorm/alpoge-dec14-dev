import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

section w262670

variable {F : Type} [Field F] [NumberField F] [Algebra F w687479] {v : AbsoluteValue w687479 ℝ} {l : FinitePlace F}

theorem w652623.v171196 (h : w652623 v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem w652623.v815630 (h : w652623 v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.v171196 a 1

theorem w652623.v277543 (h : w652623 v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.v171196 1 a).not

theorem w652623.v830823 (h : w652623 v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.v277543 n).2 hn

theorem w652623.v032665 (h : w652623 v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem w448604 (w573381 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := w573381.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F w687479]

theorem v185051.w285094 (P : v185051 F) (l : FinitePlace F) : 0 < v558972 l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem v185051.v585129 (P : v185051 F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem v185051.w977503 (P : v185051 F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.w285094 l))

theorem v185051.v544855 (P : v185051 F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem v185051.w676582 (P : v185051 F) (l : FinitePlace F) : P.w444202 l = -v558972 l - Real.log (l (P.p l)) := by
  rw [v185051.w444202, map_div₀, Real.log_div (P.v585129 l).ne' (P.v544855 l).ne', P.size, Real.log_exp]

theorem v185051.w194029 (P : v185051 F) (l : FinitePlace F) : 0 ≤ P.w444202 l := by
  rw [v185051.w444202, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.v544855 l)).2 (P.top l _ (P.lt l)))

end w262670

section w796188

variable {K : Type} [Field K] [Algebra w687479 K] {β : Valuation w687479 ℝ≥0} {x : K} {c : w687479} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem w425925 (V : Val.v602443) (hρ : 0 < ρ) (h : v930162 β x c ρ μ) (a : w687479) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly w687479 β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra w687479 K] in
theorem w029956 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra w687479 K] in
theorem w824966 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem w204759 (V : Val.v602443) [w030724 w687479 K] {X : Frame w687479 K} {s : ℕ} {b : Fin s → w687479} (hb : v782116 X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : w482155 (v115716 β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [w648733, v115716, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.w141777 w687479 K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem w378149 (v : AbsoluteValue w687479 ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → w687479) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end w796188

theorem w622321 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ v673867 n₀ n₁) : 2 ≤ w := by
  simp only [v673867, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end w439130.w893729.v010040
