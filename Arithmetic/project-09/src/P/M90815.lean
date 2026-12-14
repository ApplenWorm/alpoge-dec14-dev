import P.M61363
import P.M89577
import P.M65134
import P.M39109
import P.M47531
import P.M80865

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w813392

open w782822 w243892

variable {N n R : ℕ}


private theorem w274650 {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem w620861 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem w435613 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((w620861 h).inv hd).mul (w620861 fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem w069511 {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (w142498 : v506607 k → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem w584023 {k : ℕ} {v : v506607 k} (w573381 : v ≠ 0) : 0 < w142498 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 w573381
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem w337009 {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : v506607 k) : w098123 (S.conjTranspose * M * S) x = w098123 M (S.mulVec x) := by
  unfold w098123
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem w736457 {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : v506607 k) :
    w098123 (U.conjTranspose * U) x = w142498 (U.mulVec x) := by
  have h := w337009 U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold w098123 w142498
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem w524151 {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : v506607 k} (hx : x ≠ 0) :
    0 < w098123 M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem w931118 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    w292380 (fun x => u x + w x) z 1 = w292380 u z 1 + w292380 w z 1 := by
  have w000881 : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x w960908 hwx
    exact fderiv_add (w960908.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have w959680 : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold w292380
  rw [w000881.fderiv_eq, fderiv_add hdu w959680]
  simp only [add_apply]
  ring

private theorem w217549 (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    w292380 (fun x => a * u x) z 1 = a * w292380 u z 1 := by
  have w000881 : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x w960908
    exact fderiv_const_mul (w960908.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold w292380
  rw [w000881.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem w916361 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → v506607 k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (w573381 : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => w098123 (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (w573381 i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (w573381 j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem w572853 (w501723 : w915377) (w740395 : w889430) (w862032 : w563808) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.w250652 δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → v506607 N) (η : ℂ → v506607 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.w715738 →
        -(β : ℝ) * w189011 (X z) (deriv X z) ≤ w292380 (fun t => Real.log (w098123 (w177019 c (X t)) (η t))) z 1 := by
  obtain ⟨b, w055743, hb⟩ := w315771.w310149 w740395 w862032 hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη w458178 w861617 => le_trans ?_ (hb X η z hX hη w458178 w861617)⟩
  have hf : 0 ≤ w189011 (X z) (deriv X z) := (((w501723 N 0).2 (X z) w861617.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem w911482 (hL : w566298) (hG : w010338) (w501723 : w915377) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → v506607 N) (η : ℂ → v506607 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.w715738 →
        -(β : ℝ) * w189011 (X z) (deriv X z) ≤ w292380 (fun t => Real.log (w098123 (w177019 c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N}
    (hX : C.w369756 T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (w364656 σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (w557112 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (w959747 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (w364656 σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      w142498 (X z) ^ β * w098123 (Matrix.of (w364656 σ c L X z)) w ≤ w142498 ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [w098123, w142498]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (w557112 t ht)
  set V : v506607 n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → v506607 R := fun t => (v812463 σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have w557215 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.w715738 := fun t ht => (hX.1 t ht).1.1
  have w822548 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (w557215 t ht).1
  have w654061 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < w142498 (X t) := fun t ht => w584023 (w822548 t ht)
  have w684189 : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, w098123 (w177019 c (X t)) (η t) =
      w098123 (Matrix.of (w364656 σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (w337009 _ _ _).symm
  have w480655 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < w098123 (w177019 c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact w524151 (hpd t ht) (w684189 t ht)
  have w660744 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have w531587 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have w494636 : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have w582794 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, v812463, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (w435613 (w494636 t ht) (w557112 t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (w531587 t ht) a.succ) k).mul (w274650 (w660744 t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (w660744 t ht).contDiffAt.restrict_scalars ℝ
  have w075690 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => w098123 (w177019 c (X s)) (η s)) t := by
    intro t ht
    have w632393 : ContDiffAt ℝ ∞ (fun s => fun i j => w177019 c (X s) i j) t :=
      ((w767960.w177090 c).contDiffAt (isOpen_compl_singleton.mem_nhds (w822548 t ht))).comp t (hXC t ht)
    refine (w916361 (M := fun s => w177019 c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 w632393 i) j)
      fun i => contDiffAt_pi.1 ((w582794 t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have w929843 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => w142498 (X s)) t := fun t ht =>
    w069511.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (w098123 (w177019 c (X s)) (η s)) + (β : ℝ) * Real.log (w142498 (X s)) with hu
  have w682161 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((w075690 t ht).log (w480655 t ht).ne').add (contDiffAt_const.mul ((w929843 t ht).log (w654061 t ht).ne'))
  have w052155 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ w292380 u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (w075690 t ht').log (w480655 t ht').ne'
    have h2 := (w929843 t ht').log (w654061 t ht').ne'
    rw [hu, w931118 h1 (contDiffAt_const.mul h2), w217549 _ h2]
    have w463900 : w292380 (fun s => Real.log (w142498 (X s))) t 1 = w189011 (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : v506607 N => Real.log (w142498 y)) (X t) :=
        w069511.contDiffAt.log (w654061 t ht').ne'
      have h3 := hL.2.1 ℂ (v506607 N) (fun y => Real.log (w142498 y)) X t 1 hf (w660744 t ht')
      rw [show (fun s => Real.log (w142498 (X s))) = (fun y : v506607 N => Real.log (w142498 y)) ∘ X from rfl, h3]
      exact (((w501723 N 0).2 (X t) (w822548 t ht')).2 (deriv X t)).1
    rw [w463900]
    have w458178 : η t ≠ 0 := by
      intro h0
      have h4 := w480655 t ht'
      rw [h0] at h4
      simp [w098123] at h4
    have h5 := hβ X η t (w660744 t ht') (w582794 t ht') w458178 (w557215 t ht')
    linarith
  have w700477 : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (w142498 V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← w959747 t ht, w736457, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := w762680.w540819 hL hG w682161 w052155 w700477 z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := w480655 z₀ hz₀
  rw [hqz] at hpos
  have w098429 : Real.log (w098123 (Matrix.of (w364656 σ c L X z₀)) w) + (β : ℝ) * Real.log (w142498 (X z₀)) ≤
      Real.log (w142498 V) := by
    have w911673 : u z₀ = Real.log (w098123 (w177019 c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (w142498 (X z₀)) := rfl
    rw [w911673, hqz] at hmax
    exact hmax
  have w661260 : 0 < w142498 V := w584023 hV0
  have w462571 : 0 < w142498 (X z₀) ^ β := pow_pos (w654061 z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' w462571.ne'] at w098429
  have h7 := (Real.log_le_log_iff (mul_pos hpos w462571) w661260).1 w098429
  linarith

end w439130.w772194.w813392
