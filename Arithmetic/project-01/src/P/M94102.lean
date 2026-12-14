import P.M98322
import P.M64980

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.v795747

open w439130.w772194.w438592.w408173.w166542

private theorem w635371 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem w086785 {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => w142498 v := by
  unfold w142498; fun_prop

private theorem w135473 {N k : ℕ} : Continuous fun B : Fin k → v506607 N => v376252 B := by
  unfold v376252
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem w069511 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => w142498 y) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem w584023 {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold w142498
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem w760496 {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem w274650 {N : ℕ} {X : ℂ → v506607 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (w760496 hX i)

private theorem w067160 {N k : ℕ} {B : ℂ → Fin k → v506607 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => v015178 (B w) α) z := by
  have h : (fun w => v015178 (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [v015178, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact w760496 (w760496 hB (σ i)) (α i)

private theorem w404297 {N n : ℕ} (C : Pair N n) {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.v157218 (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.v157218, Fin.cons_zero]
    exact AnalyticAt.pi fun a => w274650 hX _
  | succ j =>
    simp only [Pair.v157218, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (w760496 (w760496 hc j) i).mul (w274650 hX _)

private theorem w454909 (hL : w566298) (hD : w010338) (hG : w915377) {N : ℕ}
    {w : ℂ → v506607 N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (w713276 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (w142498 (w 0)) ≤ Real.circleAverage (fun z => Real.log (w142498 (w z))) 0 1 := by
  have hf : ∀ y : v506607 N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : v506607 N => Real.log (w142498 y)) y := fun y hy =>
    (w069511.contDiffAt.of_le (by norm_cast)).log (w584023 hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (w142498 (w z))) z := fun z hz =>
    (hf (w z) (w713276 z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have w448553 := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      w292380 (fun z => Real.log (w142498 (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have w052155 : w292380 (fun z => Real.log (w142498 (w z))) z 1 =
        w292380 (fun y : v506607 N => Real.log (w142498 y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (v506607 N) (fun y => Real.log (w142498 y)) w z 1 (hf (w z) (w713276 z hz')) (hw z hz')
    have w687821 := ((hG N 0).2 (w z) (w713276 z hz')).2 (fderiv ℂ w z 1)
    have w463900 : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [w052155, w687821.1]
    exact mul_nonneg (mul_nonneg (by positivity) w463900) w687821.2.1
  linarith

private theorem w844189 (hL : w566298) (hD : w010338) (hG : w915377) {N k : ℕ}
    {B : ℂ → Fin k → v506607 N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (w713276 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (v376252 (B 0)) ≤ Real.circleAverage (fun z => Real.log (v376252 (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → v506607 (Fintype.card (Fin k → Fin N)) := fun z β => v015178 (B z) (eqv.symm β)
  have w156420 : ∀ z, (k.factorial : ℝ) * v376252 (B z) = w142498 (w z) := fun z => by
    have w654061 : w142498 (w z) = w142498 (v015178 (B z)) := by
      unfold w142498
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [w654061]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < v376252 (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (w713276 z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => w067160 (hB z hz) _
  have w398848 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w142498 (w z) := fun z hz => by
    rw [← w156420 z]
    exact mul_pos hfac (hpos z hz)
  have w281603 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := w398848 z hz
    rw [h] at h1
    simp [w142498] at h1
  have w463900 : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (v376252 (B z)) = Real.log (w142498 (w z)) - Real.log k.factorial := fun z hz => by
    rw [← w156420 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (w142498 (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((w069511.continuous.continuousAt.comp (hw z hz').continuousAt).log (w398848 z hz').ne').continuousWithinAt
  have key := w454909 hL hD hG hw w281603
  rw [w463900 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (w142498 (w z)) - Real.log k.factorial)
    (fun z hz => w463900 z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem w642281 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → v506607 N}
    {B : ℂ → Fin k → v506607 P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => v137121 l (X w) (B w)) z := by
  unfold v137121
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((w760496 hX i).mul (w067160 hB α))

private theorem w310208 {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : v506607 N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← w795580]
  ring

private theorem w124187 {N : ℕ} (c : ℂ) (y : v506607 N) : w142498 (c • y) = ‖c‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem w492769 {M n : ℕ} {C : Pair (M + 1) n} {Z : v748001 n} (u : w045503 C Z) {p : v506607 n × ℂ}
    (hp : p ∈ Z.w715738) : Z.v455516 u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [v748001.v455516, u.num_zero, w021680]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem w559081 {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → v506607 N) (α : Fin k → Fin N) :
    v015178 (fun a => ∑ b, A a b • F b) α = A.det * v015178 F α := by
  unfold v015178
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem w584297 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : v506607 N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → v506607 P) :
    v137121 l y (fun a => ∑ b, A a b • F b) = A.det * v137121 l y F := by
  simp only [v137121, w559081, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem w332438 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : v506607 N)
    (F : Fin k → v506607 P) : v137121 l (c • y) F = c * v137121 l y F := by
  simp only [v137121, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem w765807 (hG : w915377) (hPL : w245994) {M n : ℕ} {C : Pair (M + 1) n} {Z : v748001 n}
    (u : w045503 C Z) {w708367 : ℝ}
    (hBc : ∀ p ∈ Z.w715738, ∀ W, W = C.v157218 (Z.v455516 u.num 1 p) (fun j => Z.v455516 (u.lift j) 1 p) →
      w142498 (Z.v455516 u.num 1 p) * v376252 W ≤ w708367 * (‖v137121 u.coeff (Z.v455516 u.num 1 p) W‖ ^ 2 * (1 + w142498 p.1)) ∧
      ‖v137121 u.coeff (Z.v455516 u.num 1 p) W‖ ^ 2 * (1 + w142498 p.1) ≤ w708367 * (w142498 (Z.v455516 u.num 1 p) * v376252 W))
    {y : v506607 (M + 1)} {c : Fin n → v506607 C.R} (hy : C.v359387 y c) {q : v506607 n × ℂ}
    (hq : q ∈ Z.w715738) (w415551 : y = y 0 • Z.v455516 u.num 1 q) :
    w142498 y * v376252 (C.v157218 y c) ≤ w708367 * (‖v137121 u.coeff y (C.v157218 y c)‖ ^ 2 * (1 + w142498 q.1)) ∧
      ‖v137121 u.coeff y (C.v157218 y c)‖ ^ 2 * (1 + w142498 q.1) ≤ w708367 * (w142498 y * v376252 (C.v157218 y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.v455516 u.num 1 q with w099048
  set L : Fin n → v506607 C.R := fun j => Z.v455516 (u.lift j) 1 q with w842274
  set F := C.v157218 x L with w517647
  have hxb : C.v359387 x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [w415551, h, zero_smul])
  have w890153 : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) w415551]
    exact w310208 hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [w517647, Pair.v157218]
  have w853819 : ∀ b, v279246 C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [w517647, w842274, Pair.v157218]
  have w477261 : ∀ b, C.v157218 y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.v157218 y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.v157218, w890153 (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.v157218 y c j.succ = y 0 ^ (C.e + C.k) • v279246 C.value x (c j) := by
        funext l
        simp only [Pair.v157218, Fin.cons_succ, v279246, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [w890153 (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (w853819 _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (w477261 a)
  have hB : C.v157218 y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have w156420 : v376252 (C.v157218 y c) = ‖(Matrix.of A).det‖ ^ 2 * v376252 F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have w286148 : v137121 u.coeff y (C.v157218 y c) = (Matrix.of A).det * (y 0 * v137121 u.coeff x F) := by
    have h := w584297 u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← w332438, ← w415551]
  have hn : w142498 y = ‖y 0‖ ^ 2 * w142498 x := by
    calc w142498 y = w142498 (y 0 • x) := congrArg w142498 w415551
      _ = _ := w124187 _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖v137121 u.coeff y (C.v157218 y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖v137121 u.coeff x F‖ ^ 2 := by
    rw [w286148, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc w142498 y * v376252 (C.v157218 y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (w142498 x * v376252 F) := by
          rw [hn, w156420]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (w708367 * (‖v137121 u.coeff x F‖ ^ 2 * (1 + w142498 q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = w708367 * (‖v137121 u.coeff y (C.v157218 y c)‖ ^ 2 * (1 + w142498 q.1)) := by rw [hP]; ring
  · calc ‖v137121 u.coeff y (C.v157218 y c)‖ ^ 2 * (1 + w142498 q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖v137121 u.coeff x F‖ ^ 2 * (1 + w142498 q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (w708367 * (w142498 x * v376252 F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = w708367 * (w142498 y * v376252 (C.v157218 y c)) := by rw [hn, w156420]; ring

private theorem w249180 (hG : w915377) (hPL : w245994) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : v748001 n} (u : w045503 C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c w708367 : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.w715738, ∀ W, W = C.v157218 (Z.v455516 u.num 1 p) (fun j => Z.v455516 (u.lift j) 1 p) →
      w142498 (Z.v455516 u.num 1 p) * v376252 W ≤ w708367 * (‖v137121 u.coeff (Z.v455516 u.num 1 p) W‖ ^ 2 * (1 + w142498 p.1)) ∧
      ‖v137121 u.coeff (Z.v455516 u.num 1 p) W‖ ^ 2 * (1 + w142498 p.1) ≤ w708367 * (w142498 (Z.v455516 u.num 1 p) * v376252 W))
    (hcov : ∀ y ∈ C.w715738, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.w715738, y = y 0 • Z.v455516 u.num 1 p)
    (hbound : ∀ p ∈ Z.w715738, ‖MvPolynomial.eval (Z.v455516 u.num 1 p) A‖ ^ 2 *
        w142498 (Z.v455516 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.v455516 u.num 1 p) B‖ ^ 2 * (1 + w142498 p.1) ^ j)
    {y : v506607 (M + 1)} {b : Fin n → v506607 C.R} (hy : C.v359387 y b) (w349350 : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖v137121 u.coeff y (C.v157218 y b)‖ ^ (2 * j) *
        w142498 y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * w708367 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (w142498 y * v376252 (C.v157218 y b)) ^ j := by
  obtain ⟨q, hq, w415551⟩ := hcov y hy.1 w349350
  set x := Z.v455516 u.num 1 q with w099048
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have w771466 : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) w415551]
    exact w310208 hA _ _
  have w960248 : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) w415551]
    exact w310208 hB _ _
  have hn : w142498 y = ‖y 0‖ ^ 2 * w142498 x := by
    calc w142498 y = w142498 (y 0 • x) := congrArg w142498 w415551
      _ = _ := w124187 _ _
  have hb := hbound q hq
  have hpc := (w765807 hG hPL u hBc hy hq w415551).2
  have hs : 0 ≤ ‖v137121 u.coeff y (C.v157218 y b)‖ ^ 2 * (1 + w142498 q.1) := by
    have := w635371 q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖v137121 u.coeff y (C.v157218 y b)‖ ^ (2 * j) * w142498 y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖v137121 u.coeff y (C.v157218 y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * w142498 x ^ E) := by
        rw [w771466, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖v137121 u.coeff y (C.v157218 y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + w142498 q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖v137121 u.coeff y (C.v157218 y b)‖ ^ 2 * (1 + w142498 q.1)) ^ j := by
        rw [w960248, norm_mul, norm_pow, mul_pow (‖v137121 u.coeff y (C.v157218 y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (w708367 * (w142498 y * v376252 (C.v157218 y b))) ^ j := by
        gcongr
    _ = c * w708367 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (w142498 y * v376252 (C.v157218 y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem w422592 {m j δ K t E κ w592105 w938976 w500122 w627674 w114099 w391480 a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (w846707 : 0 ≤ t) (hj : 0 ≤ j) (w513829 : w391480 ≤ w500122) (hS : w391480 = a + j * P - b)
    (hP : w938976 + w592105 ≤ c + 2 * P + q) (hg : w592105 ≤ w627674) (hn : w938976 ≤ w114099) :
    m * ((1 + δ) * w592105 - (K - δ) * w938976) - (-E * w938976 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * w500122 + t * (w627674 + w114099) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) w846707]

set_option maxHeartbeats 400000 in
theorem w878181 : w408173 := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨w708367, hBc⟩ := u.compare
  set x := Z.v455516 u.num 1 p with w099048
  have hxb : C.v359387 x fun j => Z.v455516 (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := w492769 u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, w434634⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < w142498 x := w584023 hxb.1.1
  have hgp : 0 < v376252 (C.v157218 x fun j => Z.v455516 (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + w142498 p.1 := by linarith [w635371 p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * w142498 x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + w142498 p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have w310227 : 0 < w708367 := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : w708367 * (‖v137121 u.coeff x (C.v157218 x fun j => Z.v455516 (u.lift j) 1 p)‖ ^ 2 * (1 + w142498 p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * w708367 ^ j with hκ
  have w498617 : 0 < κ := mul_pos hc (pow_pos w310227 _)
  set A₁ := -(E : ℝ) * Real.log (w142498 x) + j * (Real.log w708367 + Real.log (1 + w142498 p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X w246440 hX hcb w966046 w755456
  have w005232 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (w755456 z hz).1.1
  set W : ℂ → Fin (n + 1) → v506607 C.P := fun z => C.v157218 (X z) (w246440 z) with w591657
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => w404297 C (hX z hz) (hcb z hz)
  have w792476 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (w755456 z hz).2
  have w327966 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have w292249 : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have w825584 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * v137121 u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * v137121 u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (w274650 (hX z hz) A).mul ((w642281 u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (w274650 (hX z hz) B).mul ((w760496 (hX z hz) 0).pow E)
  have w898539 : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := w765807 hG hPL u hBc (y := X 0) (c := w246440 0) (w755456 0 (by simp)) hp
    (by rw [w966046, hx0, one_smul])
  rw [w966046] at hP0
  have hg0 : 0 < v376252 (C.v157218 x (w246440 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (w755456 0 (by simp)).2
    rwa [w966046] at h
  have w407867 : v137121 u.coeff x (C.v157218 x (w246440 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have w567160 : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [w966046, hx0, one_pow, mul_one]; exact w434634
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) w567160
  have w017204 : S 0 ≠ 0 := by
    simp only [hS, w591657, w966046]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ w407867)) ?_
    rw [hx0, one_pow, mul_one]; exact w434634
  set Φ : ℂ → ℝ := fun z => κ * (w142498 (X z) * v376252 (W z)) ^ j / w142498 (X z) ^ E with hΦ
  have w339505 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < w142498 (X z) := w584023 (w005232 z hz)
    have w101753 : 0 < v376252 (W z) := ((hG _ _).1 _).2.1.2 (w792476 z hz)
    have w840079 : 0 ≤ Φ z := by positivity
    by_cases w670538 : MvPolynomial.eval (X z) B = 0
    · simp [hS, w670538, w840079]
    obtain ⟨q, hq, w415551⟩ := hcov (X z) (w755456 z hz).1 w670538
    have w823333 : X z 0 ≠ 0 := by
      intro h0; apply w005232 z hz; rw [w415551, h0, zero_smul]
    have w718680 := w249180 hG hPL u hA hB hc.le hBc hcov hbound (w755456 z hz) w670538
    have w372449 : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero w670538 (pow_ne_zero _ w823333)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ w372449 (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * v137121 u.coeff (X z) (W z) ^ j‖ ^ 2 * w142498 (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖v137121 u.coeff (X z) (W z)‖ ^ (2 * j) * w142498 (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * w708367 ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (w142498 (X z) * v376252 (W z)) ^ j := w718680
      _ = κ * (w142498 (X z) * v376252 (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set w164282 : ℂ → ℝ := fun z => Real.log ‖S z‖ with w147088
  set w435135 : ℂ → ℝ := fun z => Real.log (v376252 (W z)) with w859586
  set w433119 : ℂ → ℝ := fun z => Real.log (w142498 (X z)) with w452441
  have w352929 : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * w164282 z ≤ Real.log κ + j * (w433119 z + w435135 z) - E * w433119 z := by
    intro z hz w712974
    have hnz : 0 < w142498 (X z) := w584023 (w005232 z hz)
    have w101753 : 0 < v376252 (W z) := ((hG _ _).1 _).2.1.2 (w792476 z hz)
    have h1 := Real.log_le_log (by positivity) (w339505 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul w498617.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' w101753.ne'] at h1
    simp only [w147088, w452441, w859586]
    push_cast at h1 ⊢
    linarith
  have w859948 : ContinuousOn w435135 (closedBall 0 1) := fun z hz =>
    (w135473.continuousAt.comp_continuousWithinAt (w292249 z hz)).log
      (((hG _ _).1 _).2.1.2 (w792476 z hz)).ne'
  have w070360 : ContinuousOn w433119 (closedBall 0 1) := fun z hz =>
    (w086785.continuousAt.comp_continuousWithinAt (w327966 z hz)).log (w584023 (w005232 z hz)).ne'
  have w483714 : CircleIntegrable w435135 0 1 := (w859948.mono w825584).circleIntegrable zero_le_one
  have w936268 : CircleIntegrable w433119 0 1 := (w070360.mono w825584).circleIntegrable zero_le_one
  have w980695 : CircleIntegrable w164282 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => w898539 z (w825584 (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have w849384 : (fun z => C.w102475 δ 0 (X z) (w246440 z)) = fun z => (1 + δ) * w435135 z - (K - δ) * w433119 z := by
    funext z; simp [Pair.w102475, w859586, w452441, w591657, hK]
  have w298467 : CircleIntegrable (fun z => C.w102475 δ 0 (X z) (w246440 z)) 0 1 := by
    rw [w849384]
    exact (ContinuousOn.sub (continuousOn_const.mul w859948) (continuousOn_const.mul w070360)).mono w825584
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have w846707 : 0 ≤ t := by rw [ht]; linarith
  have w155656 : (0 : ℝ) < m := by exact_mod_cast hm
  have w131366 : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * w164282 z + t * (w435135 z + w433119 z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => w164282 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := w980695
    have a2 : IntervalIntegrable (fun θ => w435135 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := w483714
    have a3 : IntervalIntegrable (fun θ => w433119 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := w936268
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have w551013 : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.w102475 δ 0 (X z) (w246440 z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      w274650 (hX z hz) _
    have w152520 : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [w966046, map_mul]; exact mul_ne_zero hAx w434634
    filter_upwards [w707050 hH w152520, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := w825584 hzs
    rw [map_mul] at hz
    obtain ⟨w279884, w670538⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, w415551⟩ := hcov (X z) (w755456 z hzb).1 w670538
    have w823333 : X z 0 ≠ 0 := by
      intro h0; apply w005232 z hzb; rw [w415551, h0, zero_smul]
    have hPz : v137121 u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (w765807 hG hPL u hBc (w755456 z hzb) hq w415551).1
      intro h0
      rw [show W z = C.v157218 (X z) (w246440 z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (w584023 (w005232 z hzb)) (((hG _ _).1 _).2.1.2 (w792476 z hzb))]
    have w712974 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero w279884 (pow_ne_zero _ hPz)) (mul_ne_zero w670538 (pow_ne_zero _ w823333))
    have h1 := w352929 z hzb w712974
    have h2 : C.w102475 δ 0 (X z) (w246440 z) = (1 + δ) * w435135 z - (K - δ) * w433119 z := congrFun w849384 z
    rw [h2, hR, div_le_iff₀ w155656]
    rw [w131366] at h1
    linarith
  have w850081 := w710450 iR w298467 w551013
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage w164282 0 1 +
      t * (Real.circleAverage w435135 0 1 + Real.circleAverage w433119 0 1) - Real.log κ) / m :=
    w334514 w980695 w483714 w936268 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => w142498 (X z)) (closedBall 0 1) := w086785.comp_continuousOn w327966
  have w783857 : ContinuousOn (fun z => v376252 (W z)) (closedBall 0 1) := w135473.comp_continuousOn w292249
  have w140745 : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul w783857).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (w584023 (w005232 z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn w140745
  have w773264 : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := w339505 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have w513829 : Real.log ‖S 0‖ ≤ Real.circleAverage w164282 0 1 := w192233 w898539 hS0 w017204 w773264
  have w875819 : w433119 0 ≤ Real.circleAverage w433119 0 1 := w454909 hL hD hG hX w005232
  have w048693 : w435135 0 ≤ Real.circleAverage w435135 0 1 := w844189 hL hD hG hW w792476
  have w458187 : w433119 0 = Real.log (w142498 x) := by simp only [w452441, w966046]
  have w342449 : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖v137121 u.coeff x (C.v157218 x (w246440 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have w901616 : S 0 = MvPolynomial.eval x A * v137121 u.coeff x (C.v157218 x (w246440 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, w591657, w966046, hx0, one_pow, mul_one]
    have w671926 : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 w434634
    have w418994 : ‖v137121 u.coeff x (C.v157218 x (w246440 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 w407867)
    rw [w901616, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero w671926 w418994) hB0, Real.log_mul w671926 w418994,
      Real.log_pow]
  have w387655 : Real.log (w142498 x) + Real.log (v376252 (C.v157218 x (w246440 0))) ≤
      Real.log w708367 + 2 * Real.log ‖v137121 u.coeff x (C.v157218 x (w246440 0))‖ + Real.log (1 + w142498 p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul w310227.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have w007632 : w435135 0 = Real.log (v376252 (C.v157218 x (w246440 0))) := by simp only [w859586, w591657, w966046]
  have w531759 : C.w102475 δ 0 x (w246440 0) = (1 + δ) * w435135 0 - (K - δ) * w433119 0 := by
    rw [← w966046]; exact congrFun w849384 0
  have key : m * ((1 + δ) * w435135 0 - (K - δ) * w433119 0) - A₁ ≤
      2 * Real.circleAverage w164282 0 1 + t * (Real.circleAverage w435135 0 1 + Real.circleAverage w433119 0 1) -
        Real.log κ := by
    rw [hA₁, ← w458187]
    rw [← w458187, ← w007632] at w387655
    exact w422592 w131366 ht w846707 (Nat.cast_nonneg j) w513829 w342449 w387655 w048693 w875819
  rw [w531759]
  calc (1 + δ) * w435135 0 - (K - δ) * w433119 0 - A₁ / m
      = (m * ((1 + δ) * w435135 0 - (K - δ) * w433119 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ w155656.ne']
    _ ≤ (2 * Real.circleAverage w164282 0 1 + t * (Real.circleAverage w435135 0 1 + Real.circleAverage w433119 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key w155656.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := w850081

end w439130.w772194.v795747
