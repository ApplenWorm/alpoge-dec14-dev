import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w698217

open w439130.w772194

variable {N n : ℕ}

theorem w605034 (w501723 : w915377) {y : v506607 N} (hy : y ≠ 0) {V : Fin n → v506607 N}
    (hV : 0 < v376252 (Fin.cons y V : Fin (n + 1) → v506607 N)) :
    (n : ℝ) - ∑ j, w189011 y (V j) ≤
      -Real.log (v376252 (Fin.cons y V : Fin (n + 1) → v506607 N)) + (n + 1) * Real.log (w142498 y) := by
  set S := ∑ j, w189011 y (V j) with w677583
  set g := v376252 (Fin.cons y V : Fin (n + 1) → v506607 N) with hg
  have hG := (w501723 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ w142498 y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have w728137 : 0 < w142498 y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : w142498 y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at w728137; exact lt_irrefl _ w728137
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at w728137; exact lt_irrefl _ w728137
  have w463900 : Real.log g ≤ (n + 1) * Real.log (w142498 y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have w036682 : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [w677583]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have w871604 : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos w871604
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma w522873 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : v506607 k) :
    w098123 H (c • V) = ‖c‖ ^ 2 * w098123 H V := by
  unfold w098123
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma w472738 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × v506607 k => w098123 (Matrix.of p.1) p.2 := by
  unfold w098123
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem w989208 (w819823 : w527779) (C : w109341 N n) {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {X : ℂ → v506607 N} {b : ℂ → Fin n → v506607 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.v489398 δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.v489398 δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, w069535, hH⟩ := (w819823 N n C δ φ hφ).1
  have w825584 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.v489398 δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have w327966 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have w674471 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := w069535.comp w327966 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (w472738 (k := N)).comp_continuousOn (w674471.prodMk hV)
    refine (hQ.mono w825584).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (w825584 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.v489398 δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have w922698 : ‖z‖ = 1 := by simpa using hz
    have w861617 := hXC z (w825584 hz)
    calc ∑ j, C.v489398 δ φ (X z) (z • b z j) = ∑ j, C.v489398 δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) w861617).2, (hH (X z) w861617).2, w522873, w922698, one_pow, one_mul]
      _ ≤ n := hs z hz

end w439130.w772194.w698217
