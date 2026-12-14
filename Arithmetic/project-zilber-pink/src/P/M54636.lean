module
public import P.M25131
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Coprime.Lemmas

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field
namespace w888500

theorem w823830 {H hs b H' : ℝ} (hH : 1 ≤ H) (w136683 : 0 ≤ hs) (hb : 1 ≤ b)
    (w837062 : H' ≤ 2 * H * (1 + hs) + 1) (w231329 : 0 < H') :
    Real.log (2 * H' * b) ≤ 3 * Real.log (2 * (H + hs) * b) := by
  have ha : 1 ≤ H + hs := by linarith
  have h1 : (H + hs) ^ 2 ≤ (H + hs) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h2 : b ≤ b ^ 3 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ 3 := pow_le_pow_right₀ hb (by norm_num)
  have h3 : 2 * (2 * H * (1 + hs) + 1) ≤ 8 * (H + hs) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ H) w136683, sq_nonneg hs]
  have e : 3 * Real.log (2 * (H + hs) * b) = Real.log ((2 * (H + hs) * b) ^ 3) := by
    rw [Real.log_pow]; push_cast; ring
  rw [e]
  apply Real.log_le_log (by positivity)
  calc 2 * H' * b ≤ 2 * (2 * H * (1 + hs) + 1) * b := by gcongr
    _ ≤ 8 * (H + hs) ^ 2 * b := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ ≤ 8 * (H + hs) ^ 3 * b ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by linarith) (by positivity)
    _ = (2 * (H + hs) * b) ^ 3 := by ring

theorem w381686 {H M b : ℝ} (hH : 1 ≤ H) (hM : 1 ≤ M) (hb : 1 ≤ b) :
    Real.log (2 * (2 * H * (M + 1)) * b) ≤ 3 * (Real.log (2 * H * b) + Real.log M) := by
  have hx : 2 ≤ 2 * H * b := by nlinarith
  have h1 : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have hx2 : 4 ≤ (2 * H * b) ^ 2 := by nlinarith
  have h2 : 4 * (2 * H * b) ≤ (2 * H * b) ^ 3 := by
    calc 4 * (2 * H * b) = (2 * H * b) * 4 := by ring
      _ ≤ (2 * H * b) * (2 * H * b) ^ 2 := mul_le_mul_of_nonneg_left hx2 (by linarith)
      _ = (2 * H * b) ^ 3 := by ring
  have e : 3 * (Real.log (2 * H * b) + Real.log M) = Real.log ((2 * H * b) ^ 3 * M ^ 3) := by
    rw [Real.log_mul (x := (2 * H * b) ^ 3) (y := M ^ 3) (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]; push_cast; ring
  rw [e]
  apply Real.log_le_log (by positivity)
  calc 2 * (2 * H * (M + 1)) * b ≤ 4 * (2 * H * b) * M := by nlinarith
    _ ≤ (2 * H * b) ^ 3 * M ^ 3 := mul_le_mul h2 h1 (by linarith) (by positivity)
    _ = (2 * H * b) ^ 3 * M ^ 3 := rfl

theorem w156529 {a b : ℤ} (hab : IsCoprime a b) :
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ 0 1 = a ∧ γ 1 1 = b ∧ γ.det = 1 ∧
      ∀ i j, |γ i j| ≤ (max a.natAbs b.natAbs : ℕ) + 1 := by
  obtain ⟨u, w, huw⟩ := hab
  have hM : ∀ x : ℤ, x.natAbs ≤ max a.natAbs b.natAbs → |x| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) + 1 := by
    intro x hx
    have : (x.natAbs : ℤ) ≤ (max a.natAbs b.natAbs : ℕ) := by exact_mod_cast hx
    rw [Int.abs_eq_natAbs]; linarith
  have ha : (a.natAbs : ℤ) ≤ (max a.natAbs b.natAbs : ℕ) := by exact_mod_cast le_max_left _ _
  have hb' : (b.natAbs : ℤ) ≤ (max a.natAbs b.natAbs : ℕ) := by exact_mod_cast le_max_right _ _
  by_cases hb : b = 0
  · subst hb
    have hu : u * a = 1 := by simpa using huw
    have w350689 : |a| = 1 := by
      have := congrArg (fun x : ℤ => |x|) hu
      simp only [abs_mul, abs_one] at this
      exact Int.eq_one_of_mul_eq_one_left (abs_nonneg _) this
    refine ⟨!![0, a; -a, 0], rfl, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      have : a * a = 1 := by
        rcases abs_eq (zero_le_one) |>.mp w350689 with h | h <;> subst h <;> norm_num
      linarith
    · intro i j
      have h0 : (0 : ℤ) ≤ ((max a.natAbs (0 : ℤ).natAbs : ℕ) : ℤ) := by positivity
      fin_cases i <;> fin_cases j <;> simp [w350689] <;> linarith
  · set u' := u % b
    set w' := w + u / b * a
    have w157548 : b * (u / b) + u % b = u := by rw [Int.emod_def]; ring
    have w358853 : u' * a + w' * b = 1 := by
      simp only [u', w']; linear_combination huw + a * w157548
    have hu0 : 0 ≤ u' := Int.emod_nonneg u hb
    have w554326 : u' < (b.natAbs : ℤ) := Int.emod_lt u hb
    have hu1 : u' < |b| := by rw [Int.abs_eq_natAbs]; exact w554326
    have w743982 : 1 ≤ |b| := Int.one_le_abs hb
    have hw : |w'| ≤ |a| + 1 := by
      by_contra hcon
      push_neg at hcon
      have e1 : |w' * b| = |1 - u' * a| := by rw [← w358853]; ring_nf
      have e2 : |1 - u' * a| ≤ 1 + |b| * |a| := by
        calc |1 - u' * a| ≤ |(1 : ℤ)| + |u' * a| := abs_sub _ _
          _ = 1 + |u'| * |a| := by rw [abs_one, abs_mul]
          _ ≤ 1 + |b| * |a| := by
            rw [abs_of_nonneg hu0]; gcongr
      rw [abs_mul] at e1
      have : (|a| + 2) * |b| ≤ |w'| * |b| := by
        apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      nlinarith [abs_nonneg a]
    refine ⟨!![w', a; -u', b], rfl, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; linear_combination w358853
    · have hua : |u'| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) + 1 := by
        rw [abs_of_nonneg hu0]; linarith
      have hwa : |w'| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) + 1 := by
        rw [Int.abs_eq_natAbs a] at hw; linarith
      intro i j
      fin_cases i <;> fin_cases j
      · simpa using hwa
      · exact hM a (le_max_left _ _)
      · simpa [abs_neg] using hua
      · exact hM b (le_max_right _ _)

end w888500
end w883580.Field
