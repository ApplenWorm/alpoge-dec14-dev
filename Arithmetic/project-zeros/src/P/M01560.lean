module

public import P.M63071
public import P.M05345
public import P.M94480

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w398332

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w338688 {w : w883580.w178017} {sc : w816080} {g : w566519} {i₀ kl w202795 m Q : ℕ} [NeZero Q] (hT : w648824.w841544 sc)
    (w080981 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + w202795 ≤ g.K) (w034466 : w332475 w sc g i₀ kl w202795 m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = w958551 g i₀ kl w202795 m d row) (w824370 : a' = a) (z : w551197 w sc Q a)
    (z' : w551197 w sc Q a') : v477383.w623087 z.tow889322 z'.tow889322 (2 / sc.T) := by
  subst w824370
  subst ha
  have w944431 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have w404670 : 0 < sc.T := by linarith
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with w333378
  have hs0 : 0 ≤ s := Real.rpow_nonneg w404670.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have w078355 : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ w667311).1 h
  have w074023 : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 w667311.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le w667311.le
    rwa [add_mul, div_mul_cancel₀ _ w667311.ne', one_mul] at h2
  have w531667 : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have w052809 : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one w404670.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have w296347 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have w360554 : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) w404670.ne']
    exact Real.log_le_log hB0 w052809
  have w616890 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
  obtain ⟨w565278, w376242⟩ : ∃ w565278 : ℕ, w565278 = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have w237321 : 0 < B := by exact_mod_cast hB0
  have w529203 : 0 < w565278 := by rw [w376242]; positivity
  haveI : NeZero w565278 := ⟨w529203.ne'⟩
  have w400982 : (w565278 : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [w376242]; push_cast; ring
  have w876623 : Real.log w565278 = A * Real.log 2 + 10 * Real.log B := by
    rw [w400982, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log w565278 := by rw [w876623]; linarith
  have hhi : Real.log w565278 ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [w876623]; linarith
  have w619423 : (Q : ℝ) * sc.T ^ 10 ≤ w565278 := by
    have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log w332728).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans w078355)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ w404670.le w531667 10
    rw [w400982]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, w326185, hle⟩ :=
    w002319 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) (m := m) hK (n := m) le_rfl d row
  have w131380 : ∀ j μ, w298231 g i₀ kl w202795 m row j μ = 0 ∨ w298231 g i₀ kl w202795 m row j μ = 1 :=
    (w036835 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have w399561 : ∀ j μ, w958551 g i₀ kl w202795 m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases w131380 j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, w958551 g i₀ kl w202795 m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i := by
    intro j μ h0
    have hs : w298231 g i₀ kl w202795 m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [w298231] at hs
    obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at w713276 with hc
    · exact w713276 (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact w713276 rfl
  obtain ⟨J⟩ := (w034466 _ hst w326185 w399561 hsupp).1 w565278 hlo hhi
  exact w920300.w648824.w831460 w619423 hhi J z z'

end w920300.v193216.w058697.w398332
