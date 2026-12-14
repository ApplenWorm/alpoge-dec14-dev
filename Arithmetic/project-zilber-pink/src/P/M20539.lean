import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M58424
import P.M89190
import P.M92559

namespace v648205
namespace w122608

open Complex

private lemma w120439 (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ w486558 l A M T := by
  unfold w486558
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have w778853 : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have w468464 : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have w441309 : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) w778853) (mul_nonneg (by positivity) w468464))
    (mul_nonneg (by positivity) w441309)

private lemma w489031 (w128421 : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((w128421 n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((w128421 n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, w128421 n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, w128421 n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem w977522 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.v783835 (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * w863520 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | w713276
  · subst hS
    simp [w863520, w486558]
  obtain ⟨w271445, hj0⟩ := w713276
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw w271445 hj0)
  have hx0 : 0 ≤ x := by linarith
  have w281969 : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have w108158 : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 w281969) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨w128421, w485598⟩ : ∃ w128421 : ℕ → ℝ, w128421 = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have w917417 : ∀ n, 0 ≤ w128421 n := fun n => by rw [w485598]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((w128421 n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, w485598]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, w795119⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have w104093 : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, w795119]
    · rw [Complex.ofReal_im]; exact hM
  have w014110 : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [w795119]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.w923874 at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have w509288 : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have w857782 : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have w000959 : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have w294159 : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := w518385 S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh w857782 w000959
  simp only [hc, w104093] at key
  rw [w489031] at key
  have w362322 := w518385 S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    w108158 hh w857782 w294159
  simp only [hc, w104093] at w362322
  rw [w489031] at w362322
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at w362322
  have w974735 := w960334 w128421 w917417 x (√x) hx0 hh
  have hlo := w656839 w128421 w917417 x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = w128421 n := fun n => by rw [w485598]
  simp only [hg, ← w795119]
  set l := ∑ j ∈ S, Real.log (Q j) with w004168
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with w948971
  set M := ∑ j ∈ S, (m j : ℝ) with w357003
  set Z := w486558 l A M (2 * (√x + 1)) with w508491
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, w128421 n with w712321
  have w512847 : 0 ≤ Z := w120439 l A M _ hl hA w509288 (by linarith)
  have w344415 : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have w463900 : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set w912200 := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with w790301
  have w536209 : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ w912200 := by
    nlinarith [mul_le_mul_of_nonneg_right w344415 w512847, mul_le_mul_of_nonneg_left w463900 w509288,
      mul_le_mul_of_nonneg_left w463900 hA]
  have w132369 := mul_le_mul_of_nonneg_left w536209 hω
  have w456038 := abs_le.mp key
  have w475049 := abs_le.mp w362322
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * w912200 := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [w456038.2, w974735]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [w475049.1, hlo]
  have w724914 : μ ≤ ω * M := (le_abs_self μ).trans w014110
  have hm1 := mul_le_mul_of_nonneg_right w724914 (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have w304552 := mul_le_mul_of_nonneg_right w724914 (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have w221219 : 0 ≤ ω * M := mul_nonneg hω w509288
  have hP : w912200 + M * (√x / 2 + 3 / 2) ≤ w863520 l A M x := by
    unfold w863520
    rw [← w508491]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, w132369, hP']
  · linarith [hU, w304552, w221219, hP']

end w122608
end v648205
