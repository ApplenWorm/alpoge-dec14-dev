import Mathlib
import P.M52711

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w189907 (h0 : w847787) (hd : w207047) (a : ℝ) :
    ∃ D, w719490 D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (w520537 * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (v113116 z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (v113116 z).re * (v113116 z).re + (v113116 z).im * (v113116 z).im
  have w362226 : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt w362226 continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le w362226 continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have w619450 : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have w763517 : ∀ z ∈ K, z ∈ w099071.v017302 := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn v113116 K :=
    fun z hz => ((h0.1 z (w763517 z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have w747348 := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (w747348.mul w747348)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := w955998 hO (ch.mono w619450)
  have w640953 : U ⊆ w099071.v017302 := fun z hz => w763517 z (w619450 hz.1)
  have hinj : InjOn v113116 U := fun z hz w hw e => w710860.inj h0 hz.1.2 hw.1.2 (by
    have w456038 := abs_lt.1 hz.1.1
    have w475049 := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have w570428 : ∀ z ∈ U, v113116 z ≠ 0 := fun z hz => (v115716 h0 hz.1.2.le).2.2.1
  have w074350 : ∀ z ∈ U, w731638 z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := w596958 h0 hz.1.2.le
    have s0 := (v115716 h0 hz.1.2.le).1
    have q := w982251 hz.1.2.le
    have k := w496622 a3
    have w575353 : w316332 z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero w575353 (pow_ne_zero 3 s0)
  have pre := w385746 h0 hd hU w640953 hinj w570428 w074350
  have w451419 : (w688291 U).G ⊆ ((w688291 U).v179057 w882505).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, w704041 (w688291 U) d f → w704041 ((w688291 U).v179057 w882505) d f :=
    fun hf => w153466.up (C := w688291 U) (D := (w688291 U).v179057 w882505) subset_rfl w451419 hf
  have p2' : w858669 ((w688291 U).v179057 w882505) 1 v113116 := fun l => u (v638756 U l)
  have w171658 : w858669 ((w688291 U).v179057 w882505) 1 w731638 := fun l => u (w042049 U l)
  have w044465 : w858669 ((w688291 U).v179057 w882505) 1 w882505 :=
    w979908.2 ⟨w704041.gen (mem_insert _ _), w704041.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨w779923, gi⟩ := w979908.1 p2'
  obtain ⟨w283547, w174531⟩ := w979908.1 w044465
  obtain ⟨hr, -⟩ := w979908.1 (v500393 p2' (w365441 0 c0))
  have w410296 : w704041 ((w688291 U).v179057 w882505) 2 h := v121055 (hr.mono (by norm_num)) (w220534 2 _)
  have w153357 : w704041 ((w688291 U).v179057 w882505) 2 nn := (w779923.mul w779923).add (gi.mul gi)
  have c := w115587 (O := O) (K := K) (h := h) (nn := nn) hK w619450 ch cn
    (fun z hz k => v651521 h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have w456038 : (v113116 z).re * (v113116 z).re + (v113116 z).im * (v113116 z).im ≤ R := hz.2
      have w475049 := w596741 h0 hz.1.2
      have w303567 := w276667 a hz.1.2 hz.1.1
      linarith)
  have w116464 : ∀ z ∈ U, HasDerivAt w882505 (w520537 * w763186 z * (w731638 z * w882505 z * w882505 z / 3)) z :=
    fun z hz => w625088 h0 (w640953 hz) (w570428 z hz)
  have ex : w213904 ((w688291 U).v179057 w882505) := by
    refine ⟨fun z => w731638 z * w882505 z, fun z => w882505 z * w882505 z, fun z => v113116 z * v113116 z, (a : ℂ),
      ![fun z => (v113116 z * (starRingEnd ℂ) (w882505 z)).re, fun z => (v113116 z * (starRingEnd ℂ) (w882505 z)).im,
        fun z => (w882505 z * (starRingEnd ℂ) (w882505 z)).re],
      v500393 w171658 w044465, v500393 w044465 w044465, v500393 p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (w640953 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (w116464 z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((w116464 z hz).differentiableAt.mul (w116464 z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show w704041 _ 2 (fun z => (v113116 z * (starRingEnd ℂ) (w882505 z)).re)
        exact v048702 (fun z => by simp [Complex.mul_re]) ((w779923.mul w283547).add (gi.mul w174531))
      · show w704041 _ 2 (fun z => (v113116 z * (starRingEnd ℂ) (w882505 z)).im)
        exact v048702 (fun z => by simp [Complex.mul_im]; try ring) (v121055 (gi.mul w283547) (w779923.mul w174531))
      · show w704041 _ 2 (fun z => (w882505 z * (starRingEnd ℂ) (w882505 z)).re)
        exact v048702 (fun z => by simp [Complex.mul_re]) ((w283547.mul w283547).add (w174531.mul w174531))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, w915672⟩ := v966035 h0 a h1 h2
    obtain ⟨-, -, w586492, hc, -⟩ := v115716 h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := w785338 h0 h1
    have w827369 : ‖v113116 z * (starRingEnd ℂ) (w882505 z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (v113116 z * w882505 z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans w827369.le
      · exact (Complex.abs_im_le_norm _).trans w827369.le
      · show |(w882505 z * (starRingEnd ℂ) (w882505 z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (w915672 e).trans ?_
    have hg := (h0.1 z (w640953 hz)).2.2.2.2.2.1
    have hzt : HasDerivAt w882505 (-((w520537 * w763186 z * (-w731638 z / 3)) * w882505 z ^ 2)) z :=
      (w116464 z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [w685815 hg hzt, w799395 hg hzt, w685815 hzt hzt, w455883]
    have w535527 := w087510 (d := w520537 * w763186 z * (-w731638 z / 3)) (e := e) hc
    have k : |-2 * ‖w882505 z‖ ^ 2 * (w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z).re| =
        2 * ‖w882505 z‖ ^ 2 * |(w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w882505 z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', w121947⟩ := v038025 h0 hd pre (by norm_num) w410296 w153357 (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [w121947]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, w788879 h0 a hz.1 hz.2⟩

end w710860

open w710860 in
theorem w428749 : w847787 → v575289 → w207047 → w710860 := fun h0 _ hd a => w189907 h0 hd a

end

end w160848.K
