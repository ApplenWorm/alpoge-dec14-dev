import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

private lemma w885383 {a : ℝ} {s : ℂ} (hs : a ≤ s.re) : 1 ≤ ‖s - (a : ℂ) + 1‖ := by
  have h1 : (s - (a : ℂ) + 1).re = s.re - a + 1 := by simp
  have h2 := Complex.re_le_norm (s - (a : ℂ) + 1)
  linarith

private lemma w767175 {a : ℝ} {s : ℂ} : ‖s‖ ≤ ‖s - (a : ℂ) + 1‖ + |a - 1| := by
  have h : s = (s - (a : ℂ) + 1) + ((a - 1 : ℝ) : ℂ) := by push_cast; ring
  calc ‖s‖ = ‖(s - (a : ℂ) + 1) + ((a - 1 : ℝ) : ℂ)‖ := congrArg norm h
    _ ≤ ‖s - (a : ℂ) + 1‖ + ‖((a - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖s - (a : ℂ) + 1‖ + |a - 1| := by rw [Complex.norm_real, Real.norm_eq_abs]

private lemma w381234 {a : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    1 + ‖s‖ ≤ (2 + |a - 1|) * ‖s - (a : ℂ) + 1‖ := by
  have h1 := w885383 hs
  have h2 := w767175 (a := a) (s := s)
  have h3 : 0 ≤ |a - 1| := abs_nonneg _
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h1)]

private lemma w887714 {a : ℝ} {s : ℂ} : ‖s - (a : ℂ) + 1‖ ≤ (1 + |a - 1|) * (1 + ‖s‖) := by
  have h : s - (a : ℂ) + 1 = s - ((a - 1 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ‖s - (a : ℂ) + 1‖ ≤ ‖s‖ + |a - 1| := by
    rw [h]
    calc ‖s - ((a - 1 : ℝ) : ℂ)‖ ≤ ‖s‖ + ‖((a - 1 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + |a - 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h3 : 0 ≤ |a - 1| := abs_nonneg _
  have h4 : 0 ≤ ‖s‖ := norm_nonneg _
  nlinarith [mul_nonneg h3 h4]

private lemma w642580 {F : ℂ → ℂ} {a D : ℝ} {N : ℕ} {s : ℂ} (hs : a ≤ s.re)
    (h : ‖F s‖ ≤ D * (1 + ‖s‖) ^ N) :
    ‖F s / (s - (a : ℂ) + 1) ^ N‖ ≤ max D 0 * (2 + |a - 1|) ^ N := by
  have hw := w885383 hs
  have hpos : 0 < ‖s - (a : ℂ) + 1‖ ^ N := pow_pos (by linarith) _
  rw [norm_div, norm_pow, div_le_iff₀ hpos]
  calc ‖F s‖ ≤ D * (1 + ‖s‖) ^ N := h
    _ ≤ max D 0 * (1 + ‖s‖) ^ N :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max D 0 * ((2 + |a - 1|) * ‖s - (a : ℂ) + 1‖) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (w381234 hs) N)
          (le_max_right _ _)
    _ = max D 0 * (2 + |a - 1|) ^ N * ‖s - (a : ℂ) + 1‖ ^ N := by rw [mul_pow]; ring

private lemma w934400 {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    y ^ 2 ≤ 4 / c ^ 2 * Real.exp (c * y) := by
  have ht : 0 ≤ c * y := mul_nonneg hc.le hy
  have h1 := Real.add_one_le_exp (c * y / 2)
  have h2 : Real.exp (c * y) = Real.exp (c * y / 2) * Real.exp (c * y / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : c * y / 2 ≤ Real.exp (c * y / 2) := by linarith
  have h3 : (c * y) ^ 2 ≤ 4 * Real.exp (c * y) := by
    rw [h2]; nlinarith [mul_le_mul h4 h4 (by linarith) (Real.exp_pos _).le]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h3]

private lemma w239664 {F : ℂ → ℂ} {a b C₀ c : ℝ} {N : ℕ} (hc : 0 < c)
    (hgr : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2))
    {z : ℂ} (hz : z ∈ Complex.re ⁻¹' Set.Ioo a b) :
    ‖F z / (z - (a : ℂ) + 1) ^ N‖ ≤
      |C₀| * ‖Real.exp ((|C₀| * (2 * (|a| + |b|) ^ 2 + 2 * (4 / c ^ 2))) *
        Real.exp (c * |z.im|))‖ := by
  have w922698 : a < z.re := hz.1
  have hz2 : z.re < b := hz.2
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hw := w885383 (a := a) (s := z) w922698.le
  have hG : ‖F z / (z - (a : ℂ) + 1) ^ N‖ ≤ ‖F z‖ := by
    rw [norm_div, norm_pow]; exact div_le_self (norm_nonneg _) (one_le_pow₀ hw)
  have hF := hgr z w922698.le hz2.le
  have hy : 0 ≤ |z.im| := abs_nonneg _
  have hE : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
  have hsq := w934400 hc hy
  have w795422 : |z.re| ≤ |a| + |b| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  have hnz : ‖z‖ ≤ (|a| + |b|) + |z.im| :=
    (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have w143865 : 0 ≤ ‖z‖ := norm_nonneg _
  have hK0 : 0 ≤ |a| + |b| := by positivity
  have h1 : ‖z‖ ^ 2 ≤ 2 * (|a| + |b|) ^ 2 + 2 * |z.im| ^ 2 := by
    nlinarith [mul_le_mul hnz hnz w143865 (by linarith), sq_nonneg ((|a| + |b|) - |z.im|)]
  have w148024 : 0 ≤ 4 / c ^ 2 := by positivity
  have w382720 : ‖z‖ ^ 2 ≤ (2 * (|a| + |b|) ^ 2 + 2 * (4 / c ^ 2)) * Real.exp (c * |z.im|) := by
    nlinarith [mul_nonneg (sq_nonneg (|a| + |b|)) (sub_nonneg.2 hE)]
  have w354342 : C₀ * ‖z‖ ^ 2 ≤
      |C₀| * (2 * (|a| + |b|) ^ 2 + 2 * (4 / c ^ 2)) * Real.exp (c * |z.im|) := by
    calc C₀ * ‖z‖ ^ 2 ≤ |C₀| * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C₀| * ((2 * (|a| + |b|) ^ 2 + 2 * (4 / c ^ 2)) * Real.exp (c * |z.im|)) :=
          mul_le_mul_of_nonneg_left w382720 (abs_nonneg _)
      _ = _ := by ring
  calc ‖F z / (z - (a : ℂ) + 1) ^ N‖ ≤ ‖F z‖ := hG
    _ ≤ C₀ * Real.exp (C₀ * ‖z‖ ^ 2) := hF
    _ ≤ |C₀| * Real.exp (C₀ * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 w354342) (abs_nonneg _)

theorem w251896 {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b C₀ C : ℝ} {N : ℕ} (hab : a < b)
    (hgr : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2))
    (ha : ∀ s : ℂ, s.re = a → ‖F s‖ ≤ C * (1 + ‖s‖) ^ N)
    (hb : ∀ s : ℂ, b ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ N) :
    ∃ C' : ℝ, ∀ s : ℂ, a ≤ s.re → ‖F s‖ ≤ C' * (1 + ‖s‖) ^ N := by
  have hba : 0 < b - a := by linarith
  have hc : 0 < Real.pi / (2 * (b - a)) := by have := Real.pi_pos; positivity
  have w151901 : Real.pi / (2 * (b - a)) < Real.pi / (b - a) := by
    have h : Real.pi / (2 * (b - a)) = Real.pi / (b - a) / 2 := by field_simp
    rw [h]; exact half_lt_self (div_pos Real.pi_pos hba)
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => F s / (s - (a : ℂ) + 1) ^ N)
      {z : ℂ | a ≤ z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.div (hF z)
    · fun_prop
    · exact pow_ne_zero _ (norm_pos_iff.1 (by linarith [w885383 (a := a) (s := z) hz]))
  have w005232 : DiffContOnCl ℂ (fun s : ℂ => F s / (s - (a : ℂ) + 1) ^ N)
      (Complex.re ⁻¹' Set.Ioo a b) := by
    apply DifferentiableOn.diffContOnCl
    apply hdiff.mono
    apply closure_minimal
    · intro z hz; exact hz.1.le
    · exact isClosed_le continuous_const Complex.continuous_re
  have hB : ∃ c < Real.pi / (b - a), ∃ B,
      (fun s : ℂ => F s / (s - (a : ℂ) + 1) ^ N) =O[Filter.comap (_root_.abs ∘ Complex.im)
        Filter.atTop ⊓ Filter.principal (Complex.re ⁻¹' Set.Ioo a b)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨Real.pi / (2 * (b - a)), w151901,
      |C₀| * (2 * (|a| + |b|) ^ 2 + 2 * (4 / (Real.pi / (2 * (b - a))) ^ 2)), ?_⟩
    apply Asymptotics.IsBigO.of_bound |C₀|
    rw [Filter.eventually_inf_principal]
    exact Filter.Eventually.of_forall fun z hz => w239664 hc hgr hz
  have w700477 : ∀ s : ℂ, a ≤ s.re →
      ‖F s / (s - (a : ℂ) + 1) ^ N‖ ≤ max C 0 * (2 + |a - 1|) ^ N := by
    intro s hs
    rcases le_or_gt s.re b with h | h
    · exact PhragmenLindelof.vertical_strip (f := fun s : ℂ => F s / (s - (a : ℂ) + 1) ^ N)
        (z := s) w005232 hB
        (fun z hz => w642580 hz.ge (ha z hz))
        (fun z hz => w642580 (by linarith) (hb z hz.ge)) hs h
    · exact w642580 hs (hb s h.le)
  refine ⟨max C 0 * (2 + |a - 1|) ^ N * (1 + |a - 1|) ^ N, fun s hs => ?_⟩
  have hw := w885383 (a := a) (s := s) hs
  have w713276 : (s - (a : ℂ) + 1) ^ N ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (by linarith))
  have hFs : F s = F s / (s - (a : ℂ) + 1) ^ N * (s - (a : ℂ) + 1) ^ N :=
    (div_mul_cancel₀ _ w713276).symm
  rw [hFs, norm_mul, norm_pow]
  calc ‖F s / (s - (a : ℂ) + 1) ^ N‖ * ‖s - (a : ℂ) + 1‖ ^ N
      ≤ (max C 0 * (2 + |a - 1|) ^ N) * ((1 + |a - 1|) * (1 + ‖s‖)) ^ N :=
        mul_le_mul (w700477 s hs) (pow_le_pow_left₀ (norm_nonneg _) w887714 N) (by positivity)
          (mul_nonneg (le_max_right C 0) (by positivity))
    _ = max C 0 * (2 + |a - 1|) ^ N * (1 + |a - 1|) ^ N * (1 + ‖s‖) ^ N := by
        rw [mul_pow]; ring

end w838313

end v648205
