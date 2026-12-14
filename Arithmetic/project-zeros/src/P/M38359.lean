module
public import P.M34558

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613 MeasureTheory Set
open scoped ENNReal

def w985889 (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def w296632 (B : ℕ) : ℝ := 1 / (2 * B + 2)

def w478834 (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def w802698 (B₁ B : ℕ) (μ : ℝ) : ℝ := max (w478834 B - 4 * B * μ / w985889 B₁) 0

def w425379 (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i

def w039292 (B₁ : ℕ) : ℝ := 6 * Real.log (w985889 B₁)

private lemma w251942 (B₁ : ℕ) : (w985889 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold w985889; push_cast; ring

private lemma w251473 (B₁ : ℕ) : (0 : ℝ) < w985889 B₁ := by
  rw [w251942]; positivity

private lemma w246063 (B : ℕ) : 0 < w296632 B := by
  unfold w296632; positivity

private lemma w931731 (B : ℕ) : 0 < w478834 B := by
  unfold w478834; positivity

private lemma w426374 {B : ℕ} (hB : 2 ≤ B) : w478834 B ≤ 7 / 3 := by
  have w816854 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold w478834
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma w583211 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := w246063 B
    linarith

private lemma w777884 (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    w802698 B₁ B ν ≤ w802698 B₁ B μ := by
  unfold w802698
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / w985889 B₁ ≤ 4 * B * ν / w985889 B₁ := by gcongr
  linarith

private lemma w959417 (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma w531664 (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (w985889 B₁) := by
  refine (w959417 B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [w251942]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma w510239 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) *
        v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := w246063 B
  have w528902 : 0 ≤ w802698 B₁ B μ := le_max_right _ _
  have w278049 : w802698 B₁ B μ ≤ w478834 B := by
    unfold w802698
    apply max_le _ (w931731 B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / w985889 B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := w426374 hB
  have h1 := w654089 w528902 he (w492865 B) i
  have h2 := w684386 w528902 he i
  have w710276 : 0 ≤ 4 * w296632 B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (w802698 B₁ B μ - 4 * w296632 B * i) 0 ≤ w802698 B₁ B μ :=
    max_le (by linarith) w528902
  have h5 : (max (w802698 B₁ B μ - 4 * w296632 B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have w911673 : 8 * w296632 B * v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * w296632 B)
    linarith
  have w463900 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left w911673 w463900

theorem w123830 (B₁ : ℕ) (μ : ℝ) : Antitone (w425379 B₁ μ) := by
  intro i j hij
  unfold w425379
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (w676772 _ _ _ hij) (w583211 B)

theorem w430046 (B₁ i : ℕ) : Antitone fun μ : ℝ => w425379 B₁ μ i := by
  intro μ ν hμν
  unfold w425379
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (w985931 _ _ (w777884 B₁ B hμν) i) (w583211 B)

theorem w774446 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    w425379 B₁ μ i ≤ w039292 B₁ := by
  unfold w425379 w039292
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) *
          v872073 (w802698 B₁ B μ) (w296632 B) (w492865 B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact w510239 B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (w985889 B₁) := by
        have := w531664 B₁
        linarith

theorem w291950 {B₁ : ℕ} {μ : ℝ} (hμ : (w985889 B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    w425379 B₁ μ i = 0 := by
  unfold w425379
  apply Finset.sum_eq_zero
  intro B hB
  have w347809 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := w251473 B₁
  have hγ : w802698 B₁ B μ = 0 := by
    unfold w802698
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / w985889 B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : w478834 B ≤ 4 * (B : ℝ) / 3 := by
      unfold w478834
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, w266053 le_rfl (w246063 B).le]
  simp

theorem w052259 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (w985889 B₁ : ℝ) / 8 + 2 ≤ i) : w425379 B₁ μ i = 0 := by
  unfold w425379
  apply Finset.sum_eq_zero
  intro B hB
  have w347809 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have w808111 : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := w251473 B₁
  have he := w246063 B
  have w528902 : 0 ≤ w802698 B₁ B μ := le_max_right _ _
  have hτ := w931731 B
  have w278049 : w802698 B₁ B μ < w478834 B := by
    unfold w802698
    have : 0 < 4 * (B : ℝ) * μ / w985889 B₁ := by positivity
    exact max_lt (by linarith) hτ
  have w731842 : w802698 B₁ B μ / (4 * w296632 B) = w802698 B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold w296632
    field_simp
    ring
  have w195085 : w478834 B * ((B : ℝ) + 1) = B + 5 := by
    unfold w478834
    field_simp
  have hx : w802698 B₁ B μ / (4 * w296632 B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [w731842]
    push_cast
    rw [w251942] at hi
    have : w802698 B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← w195085]
      exact mul_lt_mul_of_pos_right w278049 (by positivity)
    linarith
  have hfix : w678774 (w802698 B₁ B μ) (w296632 B) ≤ i := by
    unfold w678774
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [w130083 w528902 he _ hfix]
  simp

end w883580.v088177
