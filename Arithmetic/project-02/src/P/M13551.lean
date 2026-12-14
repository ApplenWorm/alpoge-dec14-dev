import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w618891

lemma v418865 {E : Type} [Field E] [NumberField E] (x : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ᶠ v : FinitePlace E, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  linarith

lemma w116838 {ι : Type} [Fintype ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (a : ι) : ∏ i, f i ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact mul_le_of_le_one_right (h0 a) (Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

lemma w949270 {x : ℝ} (hx : 0 < x) : -Real.log (min 1 x) = Real.posLog x⁻¹ := by
  rw [Real.posLog_apply, Real.log_inv]
  rcases le_total 1 x with h | h
  · have := Real.log_nonneg h
    rw [min_eq_left h, Real.log_one, max_eq_left (by linarith)]
    simp
  · have := Real.log_nonpos hx.le h
    rw [min_eq_right h, max_eq_right (by linarith)]

lemma w695526 {E : Type} [Field E] [NumberField E] (c : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * (Real.posLog (v c) + Real.posLog (v c⁻¹)) ≤
      2 * Height.logHeight₁ c := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := v418865 c
  have h2 := v418865 c⁻¹
  rw [Height.logHeight₁_inv] at h2
  linarith

end w618891

theorem w618891 : w248894 := by
  intro hP N₀
  refine ⟨4 * N₀ ^ 2 + 1, ?_⟩
  intro E _ _ _ s hs b hb
  set H := ht fun i => up (b i) with hH
  have H0 : 0 ≤ H :=
    (hP.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have w657158 : ∀ i : Fin s, Height.logHeight₁ (b i) ≤ finrank ℚ E * H :=
    fun i => hP.part.2 E (Fin s) b i
  have hc : ∀ p : Fin s × Fin s,
      Height.logHeight₁ (b p.1 - b p.2) ≤ finrank ℚ E * (Real.log 2 + 2 * H) := by
    intro p
    have h1 := Height.logHeight₁_sub_le (b p.1) (b p.2)
    rw [NumberField.totalWeight_eq_finrank] at h1
    have := w657158 p.1
    have := w657158 p.2
    nlinarith
  let d : InfinitePlace E → Fin s × Fin s → ℝ := fun v p => v (b p.1 - b p.2)
  have d0 : ∀ v p, 0 ≤ d v p := fun v p => show 0 ≤ v.1 _ from v.1.nonneg _
  have w383873 : ∀ v (p : Fin s × Fin s), p.2 ≠ p.1 → 0 < d v p := fun v p h =>
    InfinitePlace.pos_iff.2 (sub_ne_zero.2 fun e => h (hb e).symm)
  let f : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
    if p.2 = p.1 then 1 else min 1 (d v p)
  have w085608 : ∀ v p, 0 < f v p := by
    intro v p
    simp only [f]
    split_ifs with h
    · exact one_pos
    · exact lt_min one_pos (w383873 v p h)
  have f1 : ∀ v p, f v p ≤ 1 := by
    intro v p
    simp only [f]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have w057609 : ∀ v p, -Real.log (f v p) = Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
    intro v p
    simp only [f]
    split_ifs with h
    · rw [h, sub_self, inv_zero, map_zero]
      simp
    · rw [map_inv₀]
      exact w618891.w949270 (w383873 v p h)
  let r : InfinitePlace E → ℝ := fun v => ∏ p, f v p
  let R : InfinitePlace E → ℝ := fun v => 1 + ∑ p, d v p
  have w575353 : ∀ v, 0 < r v := fun v => Finset.prod_pos fun p _ => w085608 v p
  have r1 : ∀ v, r v ≤ 1 := fun v =>
    Finset.prod_le_one₀ (fun p _ => (w085608 v p).le) fun p _ => f1 v p
  have w588463 : ∀ v, 1 ≤ R v := fun v =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => d0 v p)
  refine ⟨r, R, fun v => ⟨(r1 v).trans (w588463 v), w575353 v, fun i j hij => ⟨?_, ?_⟩⟩, ?_⟩
  · calc r v ≤ f v (i, j) :=
          w618891.w116838 _ (fun p => (w085608 v p).le) (f1 v) (i, j)
      _ ≤ v (b i - b j) := by
          show (if j = i then (1 : ℝ) else min 1 (v (b i - b j))) ≤ _
          simp only [hij, ↓reduceIte]
          exact min_le_right _ _
  · exact (Finset.single_le_sum (fun p _ => d0 v p) (Finset.mem_univ (i, j))).trans
      (le_add_of_nonneg_left zero_le_one)
  · have key : ∀ v : InfinitePlace E, Real.log (R v / r v) ≤
        Real.log 2 + Real.log ((s : ℝ) * s) +
          ∑ p : Fin s × Fin s,
            (Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹))) := by
      intro v
      have hR : Real.log (R v) ≤
          Real.log 2 + Real.log ((s : ℝ) * s) +
            ∑ p : Fin s × Fin s, Real.posLog (v (b p.1 - b p.2)) := by
        rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith [w588463 v])]; exact w588463 v)]
        show Real.posLog (1 + ∑ p, d v p) ≤ _
        have h1 := Real.posLog_add (x := 1) (y := ∑ p, d v p)
        have h2 := Real.posLog_sum Finset.univ (d v)
        simp only [Real.posLog_one, add_zero, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] at h1 h2
        push_cast at h2
        linarith
      have hr : Real.log (r v) = -∑ p : Fin s × Fin s, Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
        rw [Real.log_prod fun p _ => (w085608 v p).ne', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← w057609 v p, neg_neg]
      rw [Real.log_div (by linarith [w588463 v]) (w575353 v).ne', hr, Finset.sum_add_distrib]
      linarith
    have w098827 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    set g : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
      Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹)) with hg
    set a0 : ℝ := Real.log 2 + Real.log ((s : ℝ) * s) with ha0
    have e1 : ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) =
        finrank ℚ E * a0 + ∑ p, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p := by
      rw [Finset.sum_comm, ← w098827, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [mul_add, Finset.mul_sum]
    have e2 : ∑ p : Fin s × Fin s, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p ≤
        ∑ p : Fin s × Fin s, 2 * (finrank ℚ E * (Real.log 2 + 2 * H)) :=
      Finset.sum_le_sum fun p _ =>
        (w618891.w695526 (b p.1 - b p.2)).trans (by linarith [hc p])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at e2
    push_cast at e2
    have step : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (R v / r v) ≤
        ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v) (Nat.cast_nonneg _)
    have hs' : (s : ℝ) ≤ N₀ := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hss : (s : ℝ) * s ≤ (N₀ : ℝ) ^ 2 := by nlinarith
    have w931515 : Real.log ((s : ℝ) * s) ≤ (s : ℝ) * s := Real.log_le_self (by positivity)
    have w667311 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      linarith
    have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have w795580 : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
    have w660186 : a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H)) ≤ (4 * N₀ ^ 2 + 1) * (H + 1) := by
      rw [ha0]
      have : (s : ℝ) * s * H ≤ (N₀ : ℝ) ^ 2 * H := mul_le_mul_of_nonneg_right hss H0
      have : (s : ℝ) * s * Real.log 2 ≤ (N₀ : ℝ) ^ 2 * 1 :=
        mul_le_mul hss w667311 w746835 (by positivity)
      nlinarith
    calc ∑ v, (v.mult : ℝ) * Real.log (R v / r v)
        ≤ finrank ℚ E * a0 + (s : ℝ) * s * (2 * (finrank ℚ E * (Real.log 2 + 2 * H))) := by
          linarith
      _ = finrank ℚ E * (a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H))) := by ring
      _ ≤ finrank ℚ E * ((4 * N₀ ^ 2 + 1) * (H + 1)) := mul_le_mul_of_nonneg_left w660186 w795580
      _ = _ := by ring

end w439130.w893729.w303889
