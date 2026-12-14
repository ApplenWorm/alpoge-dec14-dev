import Mathlib
import P.M83901
import P.M90909
import P.M51130
import P.M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w620821

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def w427552 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => w389865 θ (α u i) (α u k)

def w925012 (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem w611328 (g : SL(2, ℤ)) : 0 ≤ w925012 g := by unfold w925012; positivity

theorem w554679 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖w760293 θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have w404670 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have w333658 := norm_nonneg z
  have hw0 := norm_nonneg w
  have w573381 : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have w125360 : ∀ j : Fin 3, ‖w676125 θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖w676125 θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (w573381 m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := w676125 θ ![z ^ 2, -2 * z, 1] with hp
  have e : w760293 θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := w125360 0
  have h1 := w125360 1
  have h2 := w125360 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem w430826 (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖w091073 g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ w925012 g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : w091073 g z = N / D := rfl
  have h1 : ‖w091073 g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have w285842 : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have w826361 : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have w560602 := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold w925012
  nlinarith

theorem w330465 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (w229198 : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖w760293 θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ v017302) (hw : w ∈ v017302) :
    ‖w389865 θ (w091073 g z) (w091073 h w)‖ ≤
      K ^ 6 * (w925012 g * (1 + ‖z‖)) ^ 12 * (w925012 h * (1 + ‖w‖)) ^ 12 * ‖w988920 z‖ * ‖w988920 w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set w475032 := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖w389865 θ (w091073 g z) (w091073 h w)‖ =
      (‖w760293 θ (w091073 g z) (w091073 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖w475032‖ ^ 12) * ‖w988920 z‖ * ‖w988920 w‖ := by
    simp only [w389865, w556020.w101440 g hz, w556020.w101440 h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖w760293 θ (w091073 g z) (w091073 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖w475032‖ ^ 12 ≤
      K ^ 6 * (w925012 g * (1 + ‖z‖)) ^ 12 * (w925012 h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (w091073 g z) (w091073 h w)
    have h2 := w430826 g z
    have h3 := w430826 h w
    calc ‖w760293 θ (w091073 g z) (w091073 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖w475032‖ ^ 12
        ≤ (K * (1 + ‖w091073 g z‖) ^ 2 * (1 + ‖w091073 h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖w475032‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖w091073 g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖w091073 h w‖) * ‖w475032‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem w879929 {n : ℕ} (P : w558414 n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ v017302, ∀ j : Fin n,
      ‖w988920 (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := w099071.J.w191729.2.2.1 P.w253539 P.w973946
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := w099071.P.w171634.w857373 P hu j
  have w588651 := w099071.P.w171634.w511360 P hu j
  have hφ := P.w134588 j (w221971 u) (w099071.P.w171634.w657218 hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : w988920 (P.β u j) = ModularForm.discriminant τ := by
    simp only [w988920]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ w588651
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [w558414.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.w973946]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem w058409 {n : ℕ} (P : w558414 n) {u : ℂ} (hu : u ∈ v017302) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (w221971 u) (w099071.P.w171634.w657218 hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (w221971 u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem w644729 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : w558414 n) :
    ∃ K : ℝ, (∀ u ∈ v017302, |u.re| ≤ 1 → ‖w427552 θ i k (w040099 γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ v017302, |u.re| ≤ 1 →
        ‖w427552 θ i k (w040099 γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, w795476, hK1⟩ := w554679 θ
  obtain ⟨C, w819175, hC⟩ := w879929 P
  have w467514 := w611328 (γ i)
  have w862522 := w611328 (γ k)
  set Q : ℝ := K1 ^ 6 * w925012 (γ i) ^ 12 * w925012 (γ k) ^ 12 * C ^ 2 with hQ
  have w307765 : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have w429416 : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have w789554 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have w671926 : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have w382530 : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ v017302, ‖w427552 θ i k (w040099 γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := w330465 θ w795476 hK1 (γ i) (γ k) (w099071.P.w171634.w857373 P hu i)
      (w099071.P.w171634.w857373 P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : w427552 θ i k (w040099 γ P) u = w389865 θ (w091073 (γ i) (P.β u i)) (w091073 (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have w354342 : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [w354342]
    have hX : 0 ≤ K1 ^ 6 * (w925012 (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (w925012 (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (w925012 (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (w925012 (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖w988920 (P.β u i)‖ * ‖w988920 (P.β u k)‖
        ≤ K1 ^ 6 * (w925012 (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (w925012 (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖w988920 (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ v017302, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖w427552 θ i k (w040099 γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖w427552 θ i k (w040099 γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu w795422
    have hy : 0 < u.im := hu
    have w247376 : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [w795422])
    have w521748 := w058409 P hu i
    have w051119 := w058409 P hu k
    rw [← hB'] at w521748 w051119
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have w076856 : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at w521748
      rw [h2] at w051119
      simp only [Nat.cast_zero, zero_mul, zero_add] at w521748 w051119
      rw [w076856, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ w307765
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [w521748]) (by linarith only [w051119]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have w400209 : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [w521748, w247376, w429416, w789554, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg w789554 hy.le,
          mul_nonneg w429416 hy.le]
      have w715245 : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [w051119, w247376, w429416, w789554, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg w789554 hy.le,
          mul_nonneg w429416 hy.le]
      have w462571 : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi w715245 (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have w041156 : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [w400209, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ w041156 (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ w307765
            exact w462571.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu w795422 => ?_, fun h1 u hu w795422 => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu w795422).1 h).trans (le_max_left _ _)
    · have := (key u hu w795422).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex w382530
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu w795422).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end w099071.I.w620821
