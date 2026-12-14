import Mathlib
import P.M33870
import P.M00242
import P.M32351
import P.M85840
import P.M30782
import P.M00018

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private def w265480 (g : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)

private lemma w301378 (g : ℂ → ℂ) (C : ℝ) (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)) :
    0 ≤ C := by
  have h0 := h 0
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

private lemma w156803 (g h : ℂ → ℂ) (hg : w265480 g) (hh : w265480 h) : w265480 (fun s => g s * h s) := by
  obtain ⟨C₁, h₁⟩ := hg
  obtain ⟨C₂, h₂⟩ := hh
  have c1 := w301378 g C₁ h₁
  have c2 := w301378 h C₂ h₂
  refine ⟨C₁ * C₂ + C₁ + C₂, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have w903376 : 0 ≤ C₁ * C₂ := mul_nonneg c1 c2
  calc ‖g s * h s‖ = ‖g s‖ * ‖h s‖ := norm_mul _ _
    _ ≤ (C₁ * Real.exp (C₁ * ‖s‖ ^ 2)) * (C₂ * Real.exp (C₂ * ‖s‖ ^ 2)) :=
        mul_le_mul (h₁ s) (h₂ s) (norm_nonneg _) (mul_nonneg c1 (Real.exp_pos _).le)
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * ‖s‖ ^ 2) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma w174936 : w265480 (fun _ => 1) :=
  ⟨1, fun s => by rw [norm_one, one_mul, one_mul]; exact Real.one_le_exp (by positivity)⟩

private lemma w962600 (g : ℂ → ℂ) (hg : w265480 g) (n : ℕ) : w265480 (fun s => g s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using w174936
  | succ n ih => simpa only [pow_succ] using w156803 _ _ ih hg

private lemma w812219 (g : ℂ → ℂ) (hg : w265480 g) : w265480 (fun s => g (s + 1)) := by
  obtain ⟨C, hC⟩ := hg
  have c0 := w301378 g C hC
  have e0 : 0 ≤ C * Real.exp (2 * C) := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp (2 * C) + 2 * C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s + 1‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 := by
    have h2 := norm_add_le s 1
    rw [norm_one] at h2
    calc ‖s + 1‖ ^ 2 ≤ (‖s‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ 2 * ‖s‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖s‖ - 1)]
  calc ‖g (s + 1)‖ ≤ C * Real.exp (C * ‖s + 1‖ ^ 2) := hC _
    _ ≤ C * Real.exp (C * (2 * ‖s‖ ^ 2 + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp (2 * C)) * Real.exp ((2 * C) * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp (2 * C) + 2 * C) * Real.exp ((C * Real.exp (2 * C) + 2 * C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma w426416 (g : ℂ → ℂ) (C : ℝ)
    (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) : w265480 g := by
  have c0 : 0 ≤ C := by
    have h0 := h 0
    rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have e0 : 0 ≤ C * Real.exp C := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp C + C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + ‖s‖ ^ 2 := by
    rcases le_total ‖s‖ 1 with hs | hs
    · have := Real.rpow_le_one (norm_nonneg s) hs (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rw [Real.rpow_two] at this
      linarith
  calc ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := h s
    _ ≤ C * Real.exp (C * (1 + ‖s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp C) * Real.exp (C * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp C + C) * Real.exp ((C * Real.exp C + C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

theorem w802373 (c : w043154 K) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.w040367 s) ∧
    ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B := by
  obtain ⟨ξ, w117084, hξ, -, w671926, ⟨C₁, hgr⟩, ⟨C₂, N, w706694⟩⟩ := w416776 c
  set r := nrRealPlaces K - c.w340140.card with hr
  set a := c.w340140.card with ha
  set q := nrComplexPlaces K with hq
  have hinv : ∀ s : ℂ, (c.v368909 s)⁻¹ =
      (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q := by
    intro s
    rw [w043154.v368909, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
  have w528665 : Differentiable ℂ fun s : ℂ => (Gammaℝ s)⁻¹ := differentiable_Gammaℝ_inv
  have w301995 : Differentiable ℂ fun s : ℂ => (Gammaℝ (s + 1))⁻¹ :=
    w528665.comp (differentiable_id.add_const 1)
  have w794002 : ∀ s : ℂ, (Gammaℂ s)⁻¹ = (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹ := by
    intro s
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  have w742565 : Differentiable ℂ fun s : ℂ => (Gammaℂ s)⁻¹ := by
    simp only [w794002]
    exact w528665.mul w301995
  have w070914 : Differentiable ℂ fun s : ℂ => (c.v368909 s)⁻¹ := by
    simp only [hinv]
    exact ((w528665.pow r).mul (w301995.pow a)).mul (w742565.pow q)
  have hgne : ∀ s : ℂ, 0 < s.re → c.v368909 s ≠ 0 := by
    intro s hs
    have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
    have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have h3 : Gammaℂ s ≠ 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one]; exact mul_ne_zero h1 h2
    rw [w043154.v368909]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
  set G : ℂ → ℂ := fun s => ξ s * (c.v368909 s)⁻¹ with hG
  have w779249 : Differentiable ℂ G := w117084.mul w070914
  have w736210 : G 0 = 0 := by
    have w221876 : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
    have w819175 : Gammaℂ 0 = 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one, w221876, zero_mul]
    by_cases hrq : r = 0 ∧ q = 0
    · have hrank := card_add_two_mul_card_eq_rank (K := K)
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hle : nrRealPlaces K ≤ a := Nat.sub_eq_zero_iff_le.mp hrq.1
      have w713276 : c.w340140.Nonempty := by
        rw [← Finset.card_pos]
        rw [← hq, hrq.2] at hrank
        omega
      simp only [hG, w671926 w713276, zero_mul]
    · have hz : c.v368909 0 = 0 := by
        rw [w043154.v368909, w221876, w819175]
        rcases not_and_or.mp hrq with h | h
        · rw [← hr, zero_pow h, zero_mul, zero_mul]
        · rw [← hq, zero_pow h, mul_zero]
      simp only [hG, hz, inv_zero, mul_zero]
  obtain ⟨f, hfd, hf⟩ := w234509 w779249 w736210
  have hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.w040367 s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      linarith
    have hgs := hgne s (by linarith)
    have h1 := hf s
    simp only [hG, hξ s hs] at h1
    apply mul_left_cancel₀ hs0
    rw [h1]
    field_simp
  have w545546 : w265480 G := by
    have w457437 : w265480 ξ := w426416 ξ C₁ hgr
    have hR : w265480 fun s : ℂ => (Gammaℝ s)⁻¹ := w166474
    have w190810 : w265480 fun s : ℂ => (Gammaℂ s)⁻¹ := w612264
    have hP : w265480 fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q :=
      w156803 (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a) (fun s : ℂ => (Gammaℂ s)⁻¹ ^ q)
        (w156803 (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r) (fun s : ℂ => (Gammaℝ (s + 1))⁻¹ ^ a)
          (w962600 _ hR r) (w962600 (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) (w812219 _ hR) a))
        (w962600 _ w190810 q)
    have hP' : w265480 fun s : ℂ => (c.v368909 s)⁻¹ := by simpa only [hinv] using hP
    exact w156803 ξ _ w457437 hP'
  obtain ⟨w661683, w868705⟩ := w545546
  have cG := w301378 G w661683 w868705
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hfd.continuous.continuousOn
  set C₀ := max w661683 M with hC₀
  have w534070 : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) := by
    intro s _ _
    have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
    have c0 : 0 ≤ C₀ := le_trans cG (le_max_left _ _)
    rcases le_total ‖s‖ 1 with hs | hs
    · have h1 : ‖f s‖ ≤ M := hM s (by simpa using hs)
      calc ‖f s‖ ≤ M := h1
        _ ≤ C₀ := le_max_right _ _
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            le_mul_of_one_le_right c0 (Real.one_le_exp (mul_nonneg c0 hx))
    · have h1 : ‖s‖ * ‖f s‖ = ‖G s‖ := by rw [← norm_mul, hf s]
      calc ‖f s‖ ≤ ‖s‖ * ‖f s‖ := le_mul_of_one_le_left (norm_nonneg _) hs
        _ = ‖G s‖ := h1
        _ ≤ w661683 * Real.exp (w661683 * ‖s‖ ^ 2) := w868705 s
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            mul_le_mul (le_max_left _ _)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
              (Real.exp_pos _).le c0
  obtain ⟨C₃, w512983⟩ := w456862 c
  set C₂' := max C₂ 0 with w560215
  set C₃' := max C₃ 0 with w540411
  have c2 : 0 ≤ C₂' := le_max_right _ _
  have w915672 : 0 ≤ C₃' := le_max_right _ _
  set C := 2 * C₂' + C₃' with hC
  have w462571 : ∀ s : ℂ, (1 + ‖s‖) ^ N ≤ (1 + ‖s‖) ^ (N + 1) := fun s =>
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) (Nat.le_succ N)
  have w059498 : ∀ s : ℂ, 0 ≤ (1 + ‖s‖) ^ (N + 1) := fun s => by positivity
  have ha' : ∀ s : ℂ, s.re = -1 / 2 → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have w344415 : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs] at this
      norm_num at this
      linarith
    have h1 : ‖s‖ * ‖f s‖ = ‖ξ s‖ * ‖c.v368909 s‖⁻¹ := by
      rw [← norm_mul, hf s, hG, norm_mul, norm_inv]
    have hxi : ‖ξ s‖ ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.v368909 s‖ := by
      calc ‖ξ s‖ ≤ C₂ * (1 + ‖s‖) ^ N * ‖c.v368909 s‖ := w706694 s hs
        _ = C₂ * ((1 + ‖s‖) ^ N * ‖c.v368909 s‖) := by ring
        _ ≤ C₂' * ((1 + ‖s‖) ^ N * ‖c.v368909 s‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C₂' * (1 + ‖s‖) ^ N * ‖c.v368909 s‖ := by ring
    have w313712 : ‖c.v368909 s‖ * ‖c.v368909 s‖⁻¹ ≤ 1 := by
      rcases eq_or_ne ‖c.v368909 s‖ 0 with h | h
      · rw [h, zero_mul]; exact zero_le_one
      · rw [mul_inv_cancel₀ h]
    have hQ : 0 ≤ C₂' * (1 + ‖s‖) ^ N := by positivity
    have h2 : ‖s‖ * ‖f s‖ ≤ C₂' * (1 + ‖s‖) ^ N := by
      rw [h1]
      calc ‖ξ s‖ * ‖c.v368909 s‖⁻¹
          ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.v368909 s‖ * ‖c.v368909 s‖⁻¹ :=
            mul_le_mul_of_nonneg_right hxi (inv_nonneg.mpr (norm_nonneg _))
        _ = C₂' * (1 + ‖s‖) ^ N * (‖c.v368909 s‖ * ‖c.v368909 s‖⁻¹) := by ring
        _ ≤ C₂' * (1 + ‖s‖) ^ N * 1 := mul_le_mul_of_nonneg_left w313712 hQ
        _ = C₂' * (1 + ‖s‖) ^ N := mul_one _
    have h3 : ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := by nlinarith [norm_nonneg (f s)]
    calc ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := h3
      _ ≤ 2 * (C₂' * (1 + ‖s‖) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w462571 s) c2) (by norm_num)
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [w059498 s, mul_nonneg w915672 (w059498 s)]
  have hb' : ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have hL : ‖c.w040367 s‖ ≤ C₃' := (w512983 s hs).trans (le_max_left _ _)
    have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    have w547274 : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ (N + 1) :=
      le_self_pow₀ (by linarith [norm_nonneg s]) (Nat.succ_ne_zero N)
    rw [hfeq s (by linarith), norm_mul]
    calc ‖s - 1‖ * ‖c.w040367 s‖ ≤ (1 + ‖s‖) * C₃' :=
          mul_le_mul hs1 hL (norm_nonneg _) (by linarith [norm_nonneg s])
      _ ≤ (1 + ‖s‖) ^ (N + 1) * C₃' := mul_le_mul_of_nonneg_right w547274 w915672
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [w059498 s, mul_nonneg c2 (w059498 s)]
  obtain ⟨C', hC'⟩ := w251896 hfd (by norm_num : (-1 / 2 : ℝ) < 2) w534070 ha' hb'
  refine ⟨f, hfd, hfeq, C', ((N + 1 : ℕ) : ℝ), fun s hs => ?_⟩
  rw [Real.rpow_natCast]
  exact hC' s hs

end w838313

end v648205
