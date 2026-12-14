module
public import P.M17391

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w883580.v088177

def w007561 (m : ℕ) : ℝ := w985889 (w592532 m) / (96 * w039292 (w592532 m))

private theorem w888627 {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ w985889 (w592532 m) ∧ w985889 (w592532 m) ≤ m ∧ 3 * m ≤ 4 * w985889 (w592532 m) := by
  unfold w985889 w592532
  omega

private theorem w751908 {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (w985889 (w592532 m)) := by
  have h12 : (12 : ℝ) ≤ w985889 (w592532 m) := by exact_mod_cast (w888627 hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem w287741 {m : ℕ} (hm : 12 ≤ m) : 1 ≤ w039292 (w592532 m) := by
  unfold w039292
  linarith [w751908 hm]

private theorem w737893 {m : ℕ} (hm : 12 ≤ m) : 0 ≤ w007561 m := by
  unfold w007561
  have := w287741 hm
  positivity

private theorem w682830 (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ w985889 B₁) :
    v538031 B₁ c μ ≤ w985889 B₁ := by
  unfold v538031 w990651
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem w313116 (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem w510066 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ w592532 m := by
  unfold w592532; omega

private theorem w192289 {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ w985889 (w592532 m) ∧ (w985889 (w592532 m) : ℝ) ≤ m := by
  have h1 : 2 ≤ w985889 (w592532 m) := by unfold w985889 w592532; omega
  have h2 : w985889 (w592532 m) ≤ m := by unfold w985889 w592532; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem w340653 {m : ℕ} (hm : 12 ≤ m) : 1 < w039292 (w592532 m) := by
  unfold w039292
  have h2 := (w192289 hm).1
  have hl : Real.log 2 ≤ Real.log (w985889 (w592532 m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem w842508 (g : w566519) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.w158275 i)
    (hj : x ∈ g.w158275 j) : False := by
  simp only [w566519.w158275, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.w890138.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.w751549.le
  linarith [hi.2, hj.1]

private theorem w326498 (g : w566519) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.w158275 i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.w158275 i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.w158275 i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.w158275 j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact w842508 g h' hxj hx
        · exact w842508 g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : w566519} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ} (h : w760944 g L m A k wd r iA w563421)
include h

theorem w944500 : (m : ℝ) / (2000 * Real.log m) ≤ w007561 m ∧ w007561 m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, w341115⟩ := w888627 hm
  have w810418 : (12 : ℝ) ≤ w985889 (w592532 m) := by exact_mod_cast h12
  have w939007 : (w985889 (w592532 m) : ℝ) ≤ m := by exact_mod_cast hle
  have w738370 : 3 * (m : ℝ) ≤ 4 * w985889 (w592532 m) := by exact_mod_cast w341115
  have w831488 := w751908 hm
  have w642148 : Real.log (w985889 (w592532 m)) ≤ Real.log m := Real.log_le_log (by linarith) w939007
  have hm0 : (0 : ℝ) < m := by linarith
  unfold w007561 w039292
  constructor
  · have w496657 : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (w985889 (w592532 m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right w738370 (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem w731642 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.w274817 L ≤ μ) :
    A * w007561 m * w155627 (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, w173933 m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.w722946
  have w934791 : (m : ℝ) ≤ A := by exact_mod_cast h.w893016
  have w721472 := h.w529570
  have hr := h.w058798 α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.w274817 L := by
    unfold w566519.w274817 w566519.w400052; exact mul_pos g.w751549 (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) w721472
  have hB := w510066 hm
  have hM := w192289 hm
  have w976298 := w340653 hm
  have w951729 := w230210 (B₁ := w592532 m) (A := A) hB (by have := h.w722946; omega) hy
  set M : ℝ := (w985889 (w592532 m) : ℝ) with w357003
  set Ω : ℝ := w039292 (w592532 m) with w960449
  set G : ℝ := w155627 (μ / wd) with w281082
  have w220495 : ∀ a, w173933 m A wd (r α) a (r α * μ) =
      depth (w985889 (w592532 m)) (w070083 (w592532 m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold w173933
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [w220495]
  rw [w313116 (fun a => depth (w985889 (w592532 m)) (w070083 (w592532 m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (w985889 (w592532 m)) (w070083 (w592532 m) A a) (μ / wd) / (μ / wd) with w677583
  have w159613 : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (w951729.trans w159613)).1
    linarith
  have w286259 : 0 < Ω := by linarith
  have w671926 : (0 : ℝ) < A := by linarith
  have w571670 : (A : ℝ) / Ω ≤ A := div_le_self w671926.le w976298.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have w362322 : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : w007561 m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := w362322.symm

theorem w310036 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.w274817 L ≤ μ) :
    ∑ a ∈ Finset.range A, (w347701 h α a hα).w024352 (r α * μ) ≤
      A * w007561 m * w155627 (μ / wd) + 100 * A := by
  classical
  set B₁ := w592532 m with w366865
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [w366865, w592532]; omega
  have hmw : w985889 B₁ ≤ m := by simp only [w366865, w592532, w985889]; omega
  have w104638 : 12 ≤ w985889 B₁ := by simp only [w366865, w592532, w985889]; omega
  have w088162 : w985889 B₁ ≤ A := hmw.trans h.w893016
  have w225238 : 1 ≤ w039292 B₁ := by
    unfold w039292
    have h12 : (12 : ℝ) ≤ w985889 B₁ := by exact_mod_cast w104638
    have he : Real.exp 1 ≤ w985889 B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have w976298 : 0 < w039292 B₁ := by linarith
  have hr := h.w058798 α hα
  have w967578 : 0 < r α := by linarith [hr.1]
  have hβ := g.w751549
  have hη := g.w890138
  have w095346 : g.β ≤ g.w274817 L := by
    unfold w566519.w274817 w566519.w400052
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have w714569 : 0 < μ := by linarith
  have hxj : g.w274817 L < r α * μ := by nlinarith [hr.1]
  have w332909 : ¬ r α * μ ≤ g.β := by linarith
  have w671926 : (0 : ℝ) < A := by exact_mod_cast h.w722946
  have w721472 := h.w529570
  have hypos : 0 < μ / wd := div_pos w714569 w721472
  have w736210 : 0 ≤ w155627 (μ / wd) := w750538 hypos
  have w394784 : w155627 (μ / wd) ≤ 4 := w735965 hypos
  have w227465 : (0 : ℝ) ≤ w985889 B₁ := Nat.cast_nonneg _
  have w493070 : w007561 m = w985889 B₁ / (96 * w039292 B₁) := rfl
  have w336326 : 0 ≤ w007561 m := by rw [w493070]; positivity
  have w428159 : w007561 m ≤ m / 96 := by
    rw [w493070]
    have w824495 : (w985889 B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (w985889 B₁ : ℝ) / (96 * w039292 B₁) ≤ w985889 B₁ / 96 :=
          div_le_div_of_nonneg_left w227465 (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have w819175 : 0 ≤ A * w007561 m * w155627 (μ / wd) + 100 * A := by positivity
  simp only [v298554.w024352, w332909, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine w326498 g w819175 _ ?_
  intro i _ hxi
  have w787637 := hxi
  simp only [w566519.w158275, Set.mem_Ioc] at w787637
  have w467514 : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold w566519.w274817 w566519.w400052 at hxj
    linarith [w787637.2]
  have hft : ∀ a, ((w347701 h α a hα).w785716 i : ℝ) = w651953 g L m A k wd (r α) (w563421 α) a i :=
    fun a => rfl
  simp only [hft, w651953, not_lt.2 w467514, ↓reduceIte, ← w366865]
  by_cases w571671 : i < w563421 α
  · simp only [w571671, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos w967578 w721472
    have w525554 : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have w415551 : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd w967578.ne').symm
    have w690699 : yi ≤ μ / wd := by
      rw [w415551]; exact div_le_div_of_nonneg_right w787637.1.le hrw.le
    have w237824 : μ / wd ≤ Real.exp g.η * yi := by
      rw [w415551, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact w787637.2
    have hmono := w362840 w690699
    simp only at hmono
    have w498175 : w155627 yi ≤ Real.exp g.η * w155627 (μ / wd) := by
      have h3 : μ / wd * w155627 (μ / wd) ≤ Real.exp g.η * yi * w155627 (μ / wd) :=
        mul_le_mul_of_nonneg_right w237824 w736210
      have h4 : yi * w155627 yi ≤ yi * (Real.exp g.η * w155627 (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 w525554
    have w354342 : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.w551512])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have w221977 : w155627 yi ≤ w155627 (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * w155627 (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul w354342 w394784 w736210 (by linarith)
      nlinarith
    rw [w313116 (fun a => (v538031 B₁ (w070083 B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (w402745 hB₁ w088162 w525554)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (v538031 B₁ (w070083 B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / w039292 B₁ *
        (w985889 B₁ / 96 * w155627 yi + 7 * w039292 B₁ + 1) := by
      have e : S = A / w039292 B₁ * (w039292 B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / w039292 B₁ * (w985889 B₁ / 96 * w155627 yi + 7 * w039292 B₁ + 1) =
        A * w007561 m * w155627 yi + 7 * A + A / w039292 B₁ := by
      rw [w493070]; field_simp
    have e2 : (A : ℝ) / w039292 B₁ ≤ A := div_le_self w671926.le w225238
    have w033666 : w007561 m * (8 * g.η) ≤ 1 := by
      have := h.w464978
      calc w007561 m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right w428159 (by linarith)
        _ ≤ 1 := by nlinarith
    have w574061 : A * w007561 m * w155627 yi ≤
        A * w007561 m * w155627 (μ / wd) + A * (w007561 m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left w221977 (mul_nonneg w671926.le w336326)
      linarith
    have w727708 : A * (w007561 m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left w033666 w671926.le
    linarith
  · simp only [w571671, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact w819175

theorem w772366 : ∑ a ∈ Finset.range A, (w112677 m A k a : ℝ) ≤ 4 * A * w007561 m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := w888627 hm
  have hB : 2 ≤ w592532 m := by unfold w592532; omega
  have w712313 : w985889 (w592532 m) ≤ A := hle.trans h.w893016
  have w581498 : (w985889 (w592532 m) : ℝ) ≤ A := by exact_mod_cast w712313
  have w976298 := w287741 hm
  have hκ := w737893 hm
  have w671926 : (0 : ℝ) < A := by exact_mod_cast h.w722946
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with w509877
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (v538031 (w592532 m) (w070083 (w592532 m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (w112677 m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (w112677 m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, w112677, w509877]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have w029106 : f 0 ≤ A := by
    have := w682830 (w592532 m) (w070083 (w592532 m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ w985889 (w592532 m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := w402745 hB w712313 hμs
  have hG := w735965 hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := w039292 (w592532 m) with w960449
  have w286259 : 0 < Ω := by linarith
  have w305320 : Ω / A * S ≤ w985889 (w592532 m) / 96 * w155627 μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have w886785 : S ≤ A * w007561 m * w155627 μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (w985889 (w592532 m) / 96 * w155627 μs + 7 * Ω + 1) =
        A * w007561 m * w155627 μs + 7 * A + A / Ω := by
      unfold w007561
      rw [← w960449]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left w305320 (by positivity)
  have w571670 : (A : ℝ) / Ω ≤ A := div_le_self w671926.le w976298
  have w926136 : (A : ℝ) * w007561 m * w155627 μs ≤ A * w007561 m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end w883580
