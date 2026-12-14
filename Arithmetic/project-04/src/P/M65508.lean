module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

open w351061 Real Matrix
open scoped Classical

namespace w220389

lemma w621106 {p N : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (b : Fin N → ℂ) (t s : ℂ) :
    w257886 G G' (∑ k, b k • c k) t s = ∑ k, b k * w257886 G G' (c k) t s := by
  unfold w257886
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma w489158 (Λ : PeriodPair) : 0 < ‖Λ.ω₁‖ := by
  have h := Λ.indep.ne_zero 0
  simp only [Matrix.cons_val_zero] at h
  exact norm_pos_iff.mpr h

lemma w598440 (w003307 : w596284) (p : ℕ) [NeZero p] (Λ : PeriodPair) (hp : Odd p)
    (hΛ : w707386 Λ) (i : Fin 2) (a : Fin 2 → ZMod p) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] : Fin 2 → ℂ) i + w030968 Λ a ∉ Λ.lattice := by
  have h := w003307 p Λ i 0 a hp hΛ (by simp)
  fin_cases i <;> simpa using h

end w220389

open w220389 in
theorem w208443 : w220389 := by
  intro w819823 hAn w003307 w460165 hCS w821411 w201916 w745501 p _ Λ N T l c hp3 hl hΛ w502249 hω w618899 hT w337249 hN w665134 hper hc w328243
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have w239942 : (1 : ℝ) ≤ l := by linarith [show (1 : ℝ) ≤ 10 ^ 8 by norm_num]
  have w108215 : l ≤ l ^ 7 := le_self_pow₀ w239942 (by norm_num)
  obtain ⟨S, G, hG⟩ := w745501 p Λ l (l ^ 7) Λ.ω₁ hodd hΛ (by linarith) w108215 w502249 (Or.inl rfl)
  obtain ⟨S', G', hG'⟩ := w745501 p Λ l (l ^ 7) Λ.ω₂ hodd hΛ (by linarith) w108215 w502249 (Or.inr rfl)
  have hC : w763298 Λ p l (l ^ 7) Λ.ω₁ S G := hG
  have hC' : w763298 Λ p l (l ^ 7) Λ.ω₂ S' G' := hG'
  have hY : (0 : ℝ) ≤ l ^ 7 := by positivity
  have hw := w489158 Λ
  set M := w547258 p N T l ‖Λ.ω₁‖ with hM
  set ε := Real.exp (-(3 * l ^ 2 * T)) with hε
  set K := (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2) with hK
  let u : Fin (w320787 l T) × Fin (2 * T) → Fin N → ℂ := fun w842588 k =>
    w257886 G G' (c k) ((w842588.1 : ℕ) / w320787 l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (w842588.2 : ℕ) / (2 * T : ℕ)))
  have hu : ∀ w842588 k, ‖u w842588 k‖ ≤ p ^ 4 * Real.exp l * K ^ 2 := by
    intro w842588 k
    have hs : ‖(Real.exp (-l ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (w842588.2 : ℕ) / (2 * T : ℕ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp]
      have h1 : (2 * π * Complex.I * ((w842588.2 : ℕ) : ℂ) / ((2 * T : ℕ) : ℂ)).re = 0 := by
        rw [Complex.div_re]; simp
      rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg l])
    have ht : |(((w842588.1 : ℕ) : ℂ) / ((w320787 l T : ℕ) : ℂ)).im| ≤ l ^ 7 := by
      rw [Complex.div_im]; simpa using hY
    exact ((hCS p Λ l (l ^ 7) (Real.exp l) S S' G G' (c k) hY hC hC' (hper k) (hc k)).2.2 _ _
      ht hs).2
  have hε0 : 0 < ε := Real.exp_pos _
  have w316566 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ 3 * l ^ 2 * T := by positivity
    linarith)
  have hM1 : 1 ≤ M := by
    rw [hM, w547258]
    have : (0 : ℝ) ≤ p ^ 4 * (N * 2 ^ T * Real.exp l) *
        ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by positivity
    linarith
  have hsum : ∀ w842588, ((2 ^ T : ℕ) : ℝ) * ∑ k, ‖u w842588 k‖ ≤ M := by
    intro w842588
    have h1 : ∑ k, ‖u w842588 k‖ ≤ N * (p ^ 4 * Real.exp l * K ^ 2) := by
      calc ∑ k, ‖u w842588 k‖ ≤ ∑ _k : Fin N, p ^ 4 * Real.exp l * K ^ 2 :=
            Finset.sum_le_sum fun k _ => hu w842588 k
        _ = N * (p ^ 4 * Real.exp l * K ^ 2) := by simp
    have h2 : ((2 ^ T : ℕ) : ℝ) * (N * (p ^ 4 * Real.exp l * K ^ 2)) =
        p ^ 4 * (N * 2 ^ T * Real.exp l) * K ^ 2 := by push_cast; ring
    have h3 : (0 : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by positivity
    rw [hM, w547258, ← hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcard : (5 * M / ε) ^ (2 * Fintype.card (Fin (w320787 l T) × Fin (2 * T))) <
      (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact w821411 p N T l ‖Λ.ω₁‖ hp3 hl hw hω w618899 hT w337249 hN w665134
  obtain ⟨b, w055743, w657158, hbu⟩ := w460165 N (2 ^ T) _ u M ε hε0 (w316566.trans hM1) hsum hcard
  refine ⟨b, w055743, ?_⟩
  set c' := ∑ k, (b k : ℂ) • c k with hc'
  have w108647 : ∀ k, ‖(b k : ℂ)‖ ≤ 2 ^ T := by
    intro k
    have := w657158 k
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have w229796 : ∀ m, c' (m + 1) = c' m := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, hper]
  have w287804 : ∀ m, ‖c' m‖ ≤ N * 2 ^ T * Real.exp l := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k, (b k : ℂ) * c k m‖ ≤ ∑ k, ‖(b k : ℂ) * c k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, 2 ^ T * Real.exp l := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (w108647 k) (hc k m) (norm_nonneg _) (by positivity)
      _ = N * 2 ^ T * Real.exp l := by simp; ring
  have w605118 : ∀ i < w320787 l T, ∀ j < 2 * T, ‖w257886 G G' c' ((i : ℕ) / w320787 l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤ ε := by
    intro i hi j hj
    have := hbu (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hc', w621106]
    exact this
  have w615373 := w201916 p Λ N T l S S' G G' c' hp3 hodd hl hΛ hω w618899 hT w337249 hN hC hC' w229796 w287804 w605118
  have w579418 : ∀ a ≤ T, ∀ k < T, w919860 Λ c' ![1, (a : ℕ)] k = 0 := by
    intro a ha k hk
    rcases w328243 b w657158 a ha k hk with h | h
    · exact h
    · exact absurd (w615373 a ha k hk) (not_lt.mpr h)
  intro v k hk
  have hx : AnalyticAt ℂ (w233411 Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] :=
    hAn p Λ c' _ fun i a => w598440 w003307 p Λ hodd hΛ i a
  exact w819823 (w233411 Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] k hx
    (fun a ha => w579418 a (by omega) k hk) v

end w387988.w875162.w683573
