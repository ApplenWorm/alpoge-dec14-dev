module
public import P.M48005
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

namespace w439130.w611278

open Complex Matrix MeasureTheory Set UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {g : ℕ}

private def w876741 (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

private def w670637 (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun j => (x j : UnitAddCircle)

private def w581583 : Set (Fin g → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) 1

private def w800960 (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (w905737 k ⬝ᵥ z))

private lemma w367935 : Continuous (w876741 (g := g)) :=
  continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)

private lemma w909274 (x : Fin g → ℝ) (m : Fin g → ℤ) :
    w876741 (x + fun j => (m j : ℝ)) = w876741 x + w905737 m := by
  funext j; simp [w876741, w905737]

private lemma w223247 : IsOpenQuotientMap (w670637 (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def w830420 (P : (Fin g → ℝ) → ℂ) (t : UnitAddTorus (Fin g)) : ℂ :=
  P (Function.surjInv w223247.surjective t)

private lemma w651574 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (x : Fin g → ℝ) :
    w830420 P (w670637 x) = P x := by
  set y := Function.surjInv w223247.surjective (w670637 x)
  have hy : w670637 y = w670637 x := Function.surjInv_eq _ _
  have hn : ∀ j, ∃ n : ℤ, x j = y j + n := by
    intro j
    have h := congrFun hy j
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨n, by simp at hn; linarith⟩
  choose n hn using hn
  have hx : x = y + fun j => (n j : ℝ) := funext fun j => by simp [hn j]
  change P y = P x
  rw [hx, hP]

private lemma w441505 (P : (Fin g → ℝ) → ℂ) (hPc : Continuous P)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) : Continuous (w830420 P) := by
  rw [← w223247.continuous_comp_iff]
  have h : w830420 P ∘ w670637 = P := funext (w651574 P hP)
  rw [h]
  exact hPc

private lemma w065682 : MeasurableSet (w581583 (g := g)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma w696173 : w581583 (g := g) ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun j => ((mem_univ_pi.mp hx) j).1.le, fun j => ((mem_univ_pi.mp hx) j).2⟩

private lemma w338300 : volume (w581583 (g := g)) = 1 := by
  simp [w581583, volume_pi_pi, Real.volume_Ioc]

private lemma w049687 {E : Type*} [NormedAddCommGroup E] {F : (Fin g → ℝ) → E}
    (hF : Continuous F) :
    IntegrableOn F w581583 :=
  (hF.continuousOn.integrableOn_Icc).mono_set w696173

private lemma w946517 :
    {x : Fin g → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} = w581583 := by
  ext x; simp [w581583]

private lemma w484547 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) :
    ∫ t, w830420 P t = ∫ x in w581583, P x := by
  rw [integral_preimage _ 0, w946517]
  congr 1 with x
  exact w651574 P hP x

private lemma w652487 (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (t : Fin g → ℝ) :
    ∫ x in w581583, P (t + x) = ∫ x in w581583, P x := by
  have w462405 : ∀ x (m : Fin g → ℤ), P (t + (x + fun j => (m j : ℝ))) = P (t + x) := by
    intro x m; rw [← add_assoc, hP]
  rw [← w484547 P hP, ← w484547 (fun x => P (t + x)) w462405]
  have h : ∀ s, w830420 (fun x => P (t + x)) s = w830420 P (w670637 t + s) := by
    intro s
    obtain ⟨x, rfl⟩ := w223247.surjective s
    rw [w651574 _ w462405]
    have : w670637 t + w670637 x = w670637 (t + x) := rfl
    rw [this, w651574 _ hP]
  simp_rw [h]
  exact integral_add_left_eq_self (w830420 P) (w670637 t)

private lemma w104772 (j : Fin g) (c : ℂ) : Pi.single j c = c • Pi.single j (1 : ℂ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma w704245 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (w : Fin g → ℂ) (j : Fin g) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ x in w581583, h (w876741 x + (w + s • Pi.single j 1)))
      s₀ := by
  set e : Fin g → ℂ := Pi.single j 1
  have w428092 : Continuous (fun p : (Fin g → ℝ) × ℂ => w876741 p.1 + (w + p.2 • e)) :=
    (w367935.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hK : IsCompact ((fun p : (Fin g → ℝ) × ℂ => w876741 p.1 + (w + p.2 • e)) ''
      (Icc 0 1 ×ˢ Metric.closedBall s₀ 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall s₀ 2)).image w428092
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hcont : ∀ s : ℂ, Continuous (fun x : Fin g → ℝ => h (w876741 x + (w + s • e))) :=
    fun s => hd.continuous.comp (w367935.add continuous_const)
  have hψ : ∀ x : Fin g → ℝ, Differentiable ℂ (fun s : ℂ => h (w876741 x + (w + s • e))) :=
    fun x => hd.comp ((differentiable_id.smul_const e).const_add w |>.const_add (w876741 x))
  have hderiv : ∀ (x : Fin g → ℝ) (s : ℂ),
      deriv (fun s : ℂ => h (w876741 x + (w + s • e))) s =
        fderiv ℂ h (w876741 x + (w + s • e)) e := by
    intro x s
    have h1 : HasDerivAt (fun s : ℂ => w876741 x + (w + s • e)) e s := by
      simpa using (((hasDerivAt_id s).smul_const e).const_add w).const_add (w876741 x)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hmeas : Measurable (fun x : Fin g → ℝ =>
      deriv (fun s : ℂ => h (w876741 x + (w + s • e))) s₀) := by
    simp_rw [hderiv]
    exact (measurable_fderiv_apply_const ℂ h e).comp
      (w367935.add continuous_const).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun s : ℂ => h (w876741 x + (w + s • e))) s)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (w049687 (hcont s₀)) hmeas.aestronglyMeasurable ?_ ?_ ?_).2.differentiableAt
  · refine (ae_restrict_mem w065682).mono fun x hx s hs => ?_
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hψ x).diffContOnCl
      (C := C) (c := s) fun z hz => hC _ ⟨(x, z), ⟨w696173 hx, ?_⟩, rfl⟩
    · simpa using hb
    · rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hs
      linarith [dist_triangle z s s₀]
  · exact w049687 continuous_const
  · exact Filter.Eventually.of_forall fun x s _ => ((hψ x) s).hasDerivAt

private lemma w972326 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + w905737 m) = h z) (w : Fin g → ℂ) (j : Fin g) (s : ℂ) :
    ∫ x in w581583, h (w876741 x + (w + s • Pi.single j 1)) =
      ∫ x in w581583, h (w876741 x + w) := by
  set φ := fun s : ℂ => ∫ x in w581583, h (w876741 x + (w + s • Pi.single j 1)) with hφ
  have w366310 := w704245 h hd w j
  have hper : ∀ (s : ℂ) (t : ℝ), φ (s + t) = φ s := by
    intro s t
    have hP : ∀ x (m : Fin g → ℤ), h (w876741 (x + fun j => (m j : ℝ)) +
        (w + s • Pi.single j 1)) = h (w876741 x + (w + s • Pi.single j 1)) := by
      intro x m; rw [w909274, add_right_comm, hp]
    have key := w652487 (fun x => h (w876741 x + (w + s • Pi.single j 1))) hP
      (Pi.single j t)
    have w573381 : ∀ x : Fin g → ℝ, w876741 (Pi.single j t + x) + (w + s • Pi.single j 1) =
        w876741 x + (w + (s + t) • Pi.single j 1) := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [w876741]; ring
      · simp [w876741, hi]
    simp only [w573381] at key
    exact key
  have hderiv : ∀ s₀, deriv φ s₀ = 0 := by
    intro s₀
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt φ L s₀ := ⟨_, (w366310 s₀).hasDerivAt⟩
    have hL' : HasDerivAt φ L (s₀ + ((0 : ℝ) : ℂ)) := by simpa using hL
    have h1 := (hL'.comp_const_add s₀ ((0 : ℝ) : ℂ)).comp_ofReal
    have h2 : (fun r : ℝ => φ (s₀ + r)) = fun _ => φ s₀ := funext fun r => hper s₀ r
    rw [h2] at h1
    rw [hL.deriv]
    exact h1.unique (hasDerivAt_const _ _)
  have := is_const_of_deriv_eq_zero (fun s => w366310 s) hderiv s 0
  simpa [hφ] using this

private lemma w250233 (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + w905737 m) = h z) (w : Fin g → ℂ) :
    ∫ x in w581583, h (w876741 x + w) = ∫ x in w581583, h (w876741 x) := by
  have key : ∀ S : Finset (Fin g), ∫ x in w581583, h (w876741 x + ∑ j ∈ S, Pi.single j (w j)) =
      ∫ x in w581583, h (w876741 x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j (w j) : Fin g → ℂ), w104772,
        w972326 h hd hp, ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

private lemma w402575 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have w220781 := w402575 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) w220781 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma w301715 :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-(2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring

private lemma w204292 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    w905737 k ⬝ᵥ w876741 x = ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [w905737, w876741, dotProduct]

private lemma w604331 (k : Fin g → ℤ) (z z' : Fin g → ℂ) :
    w800960 k (z + z') = w800960 k z * w800960 k z' := by
  simp only [w800960, dotProduct_add, mul_add, exp_add]

private lemma w139450 (k l : Fin g → ℤ) (z : Fin g → ℂ) :
    w800960 (k + l) z = w800960 k z * w800960 l z := by
  have h : w905737 (k + l) = w905737 k + w905737 l := by funext j; simp [w905737]
  simp only [w800960, h, add_dotProduct, mul_add, exp_add]

private lemma w495094 (z : Fin g → ℂ) : w800960 0 z = 1 := by
  simp [w800960, w905737, dotProduct]

private lemma w431055 (k : Fin g → ℤ) : w800960 k 0 = 1 := by
  simp [w800960]

private lemma w224403 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    w800960 (-k) z * w800960 k z = 1 := by
  rw [← w139450, neg_add_cancel, w495094]

private lemma w469603 (k m : Fin g → ℤ) : w800960 k (w905737 m) = 1 := by
  have h : w905737 k ⬝ᵥ w905737 m = ((∑ j, k j * m j : ℤ) : ℂ) := by
    simp [w905737, dotProduct]
  rw [w800960, h, show 2 * (Real.pi : ℂ) * I * ((∑ j, k j * m j : ℤ) : ℂ) =
    ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma w881804 (k : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖w800960 k z‖ = Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) := by
  rw [w800960, Complex.norm_exp]
  congr 1
  simp [w905737, dotProduct, Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private lemma w004338 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖w800960 k (w876741 x)‖ = 1 := by
  rw [w881804]
  simp [w876741]

private lemma w016584 (k : Fin g → ℤ) : Differentiable ℂ (w800960 k) := by
  unfold w800960 dotProduct
  fun_prop

private lemma w675333 (k : Fin g → ℤ) (x : Fin g → ℝ) :
    mFourier k (w670637 x) = w800960 k (w876741 x) := by
  simp only [mFourier, ContinuousMap.coe_mk, w670637, fourier_coe_apply, w800960,
    w204292]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def w318570 (f : (Fin g → ℂ) → ℂ) (k : Fin g → ℤ) : ℂ :=
  ∫ x in w581583, w800960 (-k) (w876741 x) * f (w876741 x)

private lemma w673400 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + w905737 m) = f z) (k : Fin g → ℤ) (w : Fin g → ℂ) :
    ∫ x in w581583, w800960 (-k) (w876741 x) * f (w876741 x + w) =
      w800960 k w * w318570 f k := by
  have hh : Differentiable ℂ (fun z => w800960 (-k) z * f z) :=
    (w016584 _).mul hd
  have w183322 : ∀ z (m : Fin g → ℤ), w800960 (-k) (z + w905737 m) * f (z + w905737 m) =
      w800960 (-k) z * f z := by
    intro z m; rw [w604331, w469603, mul_one, hp]
  have key := w250233 (fun z => w800960 (-k) z * f z) hh w183322 w
  simp only [w604331] at key
  rw [w318570, ← key, ← integral_const_mul]
  congr 1 with x
  have h1 := w224403 k w
  linear_combination (-(w800960 (-k) (w876741 x) * f (w876741 x + w))) * h1

private lemma w392328 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + w905737 m) = f z) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ k, ‖w318570 f k‖ ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
  have w428092 : Continuous (fun p : (Fin g → ℝ) × (Fin g → ℝ) =>
      w876741 p.1 + I • w876741 p.2) :=
    (w367935.comp continuous_fst).add
      ((w367935.comp continuous_snd).const_smul I)
  have hK : IsCompact ((fun p : (Fin g → ℝ) × (Fin g → ℝ) => w876741 p.1 + I • w876741 p.2)
      '' (Icc 0 1 ×ˢ Icc (-(fun _ => R)) (fun _ => R))) :=
    (isCompact_Icc.prod isCompact_Icc).image w428092
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨M, fun k => ?_⟩
  set y : Fin g → ℝ := fun j => if 0 ≤ k j then -R else R with w198322
  have hy : y ∈ Icc (-(fun _ => R)) (fun _ => R) := by
    constructor <;> intro j <;> simp only [y, Pi.neg_apply] <;> split_ifs <;> linarith
  have key := w673400 f hd hp k (I • w876741 y)
  have hc : w318570 f k = w800960 (-k) (I • w876741 y) *
      ∫ x in w581583, w800960 (-k) (w876741 x) * f (w876741 x + I • w876741 y) := by
    rw [key, ← mul_assoc, w224403, one_mul]
  have hj : ∀ j, (((-k) j : ℤ) : ℝ) * ((I • w876741 y) j).im = R * |(k j : ℝ)| := by
    intro j
    simp only [y, w876741, Pi.smul_apply, smul_eq_mul, Complex.mul_im, I_re, I_im,
      ofReal_re, ofReal_im, Pi.neg_apply, Int.cast_neg]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have h1 : ‖w800960 (-k) (I • w876741 y)‖ =
      Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
    rw [w881804]
    simp_rw [hj, ← Finset.mul_sum]
    ring_nf
  have h2 : ‖∫ x in w581583, w800960 (-k) (w876741 x) *
      f (w876741 x + I • w876741 y)‖ ≤ M := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := w581583 (g := g))
      (C := M) (by simp [w338300]) (f := fun x => w800960 (-k) (w876741 x) *
        f (w876741 x + I • w876741 y)) fun x hx => by
      rw [norm_mul, w004338, one_mul]
      exact hM _ ⟨(x, y), ⟨w696173 hx, hy⟩, rfl⟩
    simpa [Measure.real, w338300] using hb
  rw [hc, norm_mul, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma w934285 (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + w905737 m) = f z) (z : Fin g → ℂ) :
    HasSum (fun k => w318570 f k * w800960 k z) (f z) := by
  set P : (Fin g → ℝ) → ℂ := fun x => f (w876741 x + z) with w799076
  have hPc : Continuous P := hd.continuous.comp (w367935.add continuous_const)
  have hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x := by
    intro x m; simp only [P]; rw [w909274, add_right_comm, hp]
  set F : C(UnitAddTorus (Fin g), ℂ) := ⟨w830420 P, w441505 P hPc hP⟩
  have hcoeff : ∀ k, mFourierCoeff F k = w318570 f k * w800960 k z := by
    intro k
    rw [mFourierCoeff_eq_integral F k 0]
    rw [w946517, mul_comm, ← w673400 f hd hp k z]
    congr 1 with x
    change mFourier (-k) (w670637 x) • w830420 P (w670637 x) = _
    rw [w651574 P hP, w675333, smul_eq_mul]
  set R : ℝ := ∑ j, |(z j).im| + 1 with w726349
  obtain ⟨M, hM⟩ := w392328 f hd hp R (by positivity)
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0)
  have w301880 : Summable fun k : Fin g → ℤ => M * ∏ j, Real.exp (-(2 * Real.pi) * |(k j : ℝ)|) :=
    (w402575 g (fun _ n => Real.exp (-(2 * Real.pi) * |(n : ℝ)|))
      (fun _ _ => (Real.exp_pos _).le) fun _ => w301715).mul_left M
  have hsum : Summable (mFourierCoeff F) := by
    refine Summable.of_norm_bounded w301880 fun k => ?_
    rw [hcoeff, norm_mul, w881804, ← Real.exp_sum]
    have w354342 : -(2 * Real.pi * R * ∑ j, |(k j : ℝ)|) + -(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)
        ≤ ∑ j, -(2 * Real.pi) * |(k j : ℝ)| := by
      have hle : -(∑ j, (k j : ℝ) * (z j).im) ≤ (R - 1) * ∑ j, |(k j : ℝ)| := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb : |(z j).im| ≤ R - 1 := by
          rw [w726349, add_sub_cancel_right]
          exact Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h1 : -((k j : ℝ) * (z j).im) ≤ |(k j : ℝ)| * |(z j).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (k j : ℝ)]
      rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    calc ‖w318570 f k‖ * Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im))
        ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) *
          Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) :=
          mul_le_mul_of_nonneg_right (hM k) (Real.exp_pos _).le
      _ ≤ M * Real.exp (∑ j, -(2 * Real.pi) * |(k j : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr w354342) w646646
  have key := hasSum_mFourier_series_apply_of_summable hsum (w670637 0)
  have h0 : w876741 (0 : Fin g → ℝ) = 0 := by funext j; simp [w876741]
  convert key using 1
  · funext k
    rw [hcoeff, w675333, smul_eq_mul, h0, w431055, mul_one]
  · change _ = w830420 P (w670637 0)
    rw [w651574 P hP]
    simp [P, h0]

private lemma w077198 {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (hf : w182735 a τ f) (k m : Fin g → ℤ) :
    w800960 k (τ *ᵥ w905737 m) * w318570 f k =
      exp (-(Real.pi * I * a * (w905737 m ⬝ᵥ τ *ᵥ w905737 m))) *
        w318570 f (k + (a : ℤ) • m) := by
  have hp : ∀ z (m : Fin g → ℤ), f (z + w905737 m) = f z := fun z m => (hf.2 m z).1
  rw [← w673400 f hf.1 hp k, w318570, ← integral_const_mul]
  congr 1 with x
  rw [(hf.2 m (w876741 x)).2]
  have hm : w905737 (-((a : ℤ) • m)) = -((a : ℂ) • w905737 m) := by
    funext j; simp [w905737]
  have h1 : w800960 (-(k + (a : ℤ) • m)) (w876741 x) = w800960 (-k) (w876741 x) *
      exp (-(2 * Real.pi * I * a * (w905737 m ⬝ᵥ w876741 x))) := by
    rw [neg_add, w139450]
    congr 1
    rw [w800960, hm, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring_nf
  rw [h1, show ∀ A B : ℂ, exp (-A - B) = exp (-A) * exp (-B) from fun A B => by
    rw [sub_eq_add_neg, exp_add]]
  ring

private lemma w749189 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma w520701 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v u : Fin g → ℂ) (c : ℂ) :
    (v + c • u) ⬝ᵥ τ *ᵥ (v + c • u) =
      v ⬝ᵥ τ *ᵥ v + 2 * c * (v ⬝ᵥ τ *ᵥ u) + c ^ 2 * (u ⬝ᵥ τ *ᵥ u) := by
  have hs := w749189 hτ u v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hs]
  ring

private def w601106 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (k : Fin g → ℤ) : ℂ :=
  w318570 f k * exp (-(Real.pi * I / a * (w905737 k ⬝ᵥ τ *ᵥ w905737 k)))

private lemma w397147 {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (ha : 0 < a) (hτ : τ.IsSymm) (hf : w182735 a τ f) (k m : Fin g → ℤ) :
    w601106 a τ f (k + (a : ℤ) • m) = w601106 a τ f k := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := w077198 hf k m
  set A := Real.pi * I * a * (w905737 m ⬝ᵥ τ *ᵥ w905737 m)
  have hc : w318570 f (k + (a : ℤ) • m) =
      exp A * w800960 k (τ *ᵥ w905737 m) * w318570 f k := by
    rw [mul_assoc, h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have w573381 : w905737 (k + (a : ℤ) • m) = w905737 k + (a : ℂ) • w905737 m := by
    funext j; simp [w905737]
  rw [w601106, w601106, hc, w573381, w520701 hτ, w800960]
  rw [show ∀ X Y c Z : ℂ, X * Y * c * Z = c * (X * Y * Z) from fun _ _ _ _ => by ring,
    ← exp_add, ← exp_add]
  congr 2
  simp only [A]
  field_simp
  ring

theorem w847109 : w757716 := by
  intro g a τ ha hτ f hf
  have hp : ∀ z (m : Fin g → ℤ), f (z + w905737 m) = f z := fun z m => (hf.2 m z).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpos : (0 : ℤ) < a := by exact_mod_cast ha
  set idx : (Fin g → Fin a) × (Fin g → ℤ) → (Fin g → ℤ) :=
    fun p => (fun j => ((p.1 j : ℕ) : ℤ)) + (a : ℤ) • p.2 with hidx
  have key : ∀ (r r' : ℕ) (s s' : ℤ), r < a → r' < a → (r : ℤ) + a * s = r' + a * s' →
      r = r' ∧ s = s' := by
    intro r r' s s' hr hr' h
    have h1 : ((r : ℤ) + a * s) % a = ((r' : ℤ) + a * s') % a := by rw [h]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')] at h1
    have w227885 : r = r' := by exact_mod_cast h1
    subst w227885
    exact ⟨rfl, mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') (by linarith)⟩
  have hbij : Function.Bijective idx := by
    constructor
    · rintro ⟨u, n⟩ ⟨u', n'⟩ h
      have hj : ∀ j, (u j : ℕ) = u' j ∧ n j = n' j := fun j =>
        key _ _ _ _ (u j).2 (u' j).2 (by simpa [idx] using congrFun h j)
      exact Prod.ext (funext fun j => Fin.ext (hj j).1) (funext fun j => (hj j).2)
    · intro k
      refine ⟨(fun j => ⟨(k j % a).toNat, ?_⟩, fun j => k j / a), ?_⟩
      · have := Int.emod_nonneg (k j) hpos.ne'; have := Int.emod_lt_of_pos (k j) hpos; omega
      · funext j
        simp only [idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        rw [Int.emod_def]
        ring
  set e := Equiv.ofBijective idx hbij
  have w220495 : ∀ (z : Fin g → ℂ) (u : Fin g → Fin a) (n : Fin g → ℤ),
      w601106 a τ f (fun j => ((u j : ℕ) : ℤ)) *
        (let w : Fin g → ℂ := fun j => n j + (((u j : ℕ) : ℤ) : ℂ) / a;
          exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))) =
      w318570 f (idx (u, n)) * w800960 (idx (u, n)) z := by
    intro z u n
    have w462425 : idx (u, n) = (fun j => ((u j : ℕ) : ℤ)) + (a : ℤ) • n := rfl
    rw [← w397147 ha hτ.1 hf (fun j => ((u j : ℕ) : ℤ)) n, ← w462425]
    have hw : (fun j => (n j : ℂ) + (((u j : ℕ) : ℤ) : ℂ) / a) =
        (a : ℂ)⁻¹ • w905737 (idx (u, n)) := by
      funext j
      simp only [w905737, hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hw, w601106, w800960, mul_assoc, ← exp_add]
    congr 2
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hfz : f = ∑ u : Fin g → Fin a, w601106 a τ f (fun j => ((u j : ℕ) : ℤ)) •
      w330729 a τ (fun j => ((u j : ℕ) : ℤ)) := by
    funext z
    have hs := w934285 f hf.1 hp z
    rw [← e.hasSum_iff] at hs
    have w423081 : ∀ u : Fin g → Fin a,
        HasSum (fun n => ((fun k => w318570 f k * w800960 k z) ∘ e) (u, n))
          (w601106 a τ f (fun j => ((u j : ℕ) : ℤ)) *
            w330729 a τ (fun j => ((u j : ℕ) : ℤ)) z) := by
      intro u
      convert (hs.summable.prod_factor u).hasSum using 1
      rw [w330729, ← tsum_mul_left]
      exact tsum_congr fun n => w220495 z u n
    have hsum := hs.prod_fiberwise w423081
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsum.unique (hasSum_fintype _)
  rw [hfz]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end w439130.w611278
