module
public import P.M03453
public import P.M07945
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w318257

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w592601 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    w081091 n (c • a) (d • b) = (c : ℝ) * d * w081091 n a b := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w001316 (c : ℝ≥0) (P : w189047) (h η : ℝ) : (c • P).w321324 h η = c • P.w321324 h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [w189047.w321324, hμ]

theorem w431797 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.w099495 w hX
  have h2 := J'.w099495 w hX
  have h3 := J.w366186 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have w076856 : 0 ≤ E := by
    have := sc.w126749
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    positivity
  have hG : (c : ℝ) ^ 2 * w081091 sc.n a a + (d : ℝ) ^ 2 * w081091 sc.n b b -
      2 * (c * d * w081091 sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * w081091 sc.n a a = w081091 sc.n (c • a) (c • a) := by
      rw [w592601]; ring
    have e2 : (d : ℝ) ^ 2 * w081091 sc.n b b = w081091 sc.n (d • b) (d • b) := by
      rw [w592601]; ring
    have w694113 : (c : ℝ) * d * w081091 sc.n a b = w081091 sc.n (c • a) (d • b) := by
      rw [w592601]
    rw [e1, e2, w694113, hcd]
    ring
  have w469865 : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * w225675 (J.Y X) ^ 2 + (d : ℝ) ^ 2 * w225675 (J'.Y X) ^ 2 - 2 * (c * d * w530770 (J.Y X) (J'.Y X)) := by
    have hip : w530770 (c • J.Y X) (d • J'.Y X) = c * d * w530770 (J.Y X) (J'.Y X) := by
      rw [w335579]
    rw [← hip]
    unfold w530770
    rw [w889675, w889675]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have w579870 : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have w924906 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt w076856, w469865]
    have w456038 : (c : ℝ) ^ 2 * w225675 (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (w081091 sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have w475049 : (d : ℝ) ^ 2 * w225675 (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (w081091 sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have w303567 : (c : ℝ) * d * (w081091 sc.n a b - E) ≤ c * d * w530770 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 w579870)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 w579870) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem w751303 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : v599355.w929785 r η k₀ i j k ≤ 1 := by
  unfold v599355.w929785 v599355.v407895
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem w365278 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    v599355.w929785 r η k₀ i j k = 0 := by
  unfold v599355.w929785 v599355.v407895
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem w814402 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : v599355.w929785 r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < w517947 η := by
  unfold v599355.w929785 at h
  unfold w517947
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem w351821 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) {P : w189047} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (w764736 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ v599355.w929785 r η k₀ i j k) :
    (c • P).v364617 r k₀ (w517947 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.w879364
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := w764736 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' w610183 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k w610183
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (w751303 r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (w365278 hN.w879364 η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine w814402 (r := r) hN.w890138 hN.w721048 i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end w920300.v468098.w318257
