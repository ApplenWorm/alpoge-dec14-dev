import Mathlib
import P.M10695
import P.M58674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w801682

open Metric Set Module w273655 w852649 w766571 w615339

theorem w548048 (t : ℝ) : w124289 t ^ 2 < 1 ∧ t = w124289 t * (1 - w124289 t * w124289 t)⁻¹ ∧
    HasDerivAt w124289 ((1 - w124289 t * w124289 t) * (1 - w124289 t * w124289 t) * (1 + w124289 t * w124289 t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have w197245 := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold w124289
  refine ⟨?_, ?_, w197245.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem w392643 (u : ℝ) : 0 < w915658 u ∧ u = w915658 u + (-1) * (w915658 u)⁻¹ ∧
    HasDerivAt w915658 (w915658 u * w915658 u * (1 + w915658 u * w915658 u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have w197245 := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold w915658
  refine ⟨?_, ?_, w197245.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem w063585 (t u : ℝ) : (w407476 t u).re = w124289 t := by simp [w407476]
theorem w918685 (t u : ℝ) : (w407476 t u).im = 3 / 4 + w915658 u := by simp [w407476]

theorem w074565 (t u : ℝ) : |(w407476 t u).re| < 1 ∧ 3 / 4 < (w407476 t u).im := by
  rw [w063585, w918685]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (w548048 t).1, by linarith [(w392643 u).1]⟩

theorem w530443 (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => w407476 p.1 p.2) := by
  have h1 : ContDiff ℝ k w124289 := by
    unfold w124289
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k w915658 := by
    unfold w915658
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold w407476
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem w812283 : range (fun p : ℝ × ℝ => w407476 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact w074565 _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (w407476 _ _).re = _
    rw [w063585, w124289, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (w407476 _ _).im = _
    rw [w918685, w915658]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def w326116 : List (ℂ → ℂ) := [id, w188036, w137746, w316332, fun z => (w849597 z)⁻¹]
noncomputable def v154339 (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def v273172 (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def w476069 : List (ℂ → ℝ) :=
  v154339 :: v273172 :: (w326116.map (fun f z => (f z).re) ++ w326116.map (fun f z => (f z).im))

theorem w025671 {h : ℂ → ℝ} : h ∈ w476069 ↔ h = v154339 ∨ h = v273172 ∨ (∃ f ∈ w326116, (fun z => (f z).re) = h) ∨
    ∃ f ∈ w326116, (fun z => (f z).im) = h := by
  simp only [w476069, List.mem_cons, List.mem_append, List.mem_map]

theorem w363085 {f : ℂ → ℂ} : f ∈ w326116 ↔ f = id ∨ f = w188036 ∨ f = w137746 ∨ f = w316332 ∨ f = fun z => (w849597 z)⁻¹ := by
  simp only [w326116, List.mem_cons, List.not_mem_nil, or_false]

theorem w755986 : IsOpen w099071.v017302 := isOpen_lt continuous_const Complex.continuous_im

theorem w246035 (w271445 : w847787) {z : ℂ} (hz : z ∈ w099071.v017302) :
    HasDerivAt (fun z => (w849597 z)⁻¹) (-w520537 * (w188036 z * (w849597 z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := w271445.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (w755986.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, v153280]; push_cast; field_simp
  · show (w849597 w)⁻¹ = (w763186 w ^ 6)⁻¹
    rw [(w271445.1 w hw).2.1]

theorem w274395 (w271445 : w847787) {f : ℂ → ℂ} (hf : f ∈ w326116) (k : ℕ) : ContDiffOn ℝ k f w099071.v017302 := by
  have : DifferentiableOn ℂ f w099071.v017302 := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := w271445.1 z hz
    rcases w363085.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (w246035 w271445 hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn w755986).restrict_scalars ℝ

theorem w258261 (w271445 : w847787) {h : ℂ → ℝ} (hh : h ∈ w476069) (k : ℕ) : ContDiffOn ℝ k h w099071.v017302 := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases w025671.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (w274395 w271445 hf k)
  · exact c2.comp_contDiffOn (w274395 w271445 hf k)

def v634011 : w151962 ℂ := ⟨w099071.v017302, {h | h ∈ w476069}⟩

theorem w057625 {f : ℂ → ℂ} (hf : f ∈ w326116) : w858669 v634011 1 f :=
  (w141333 _ _).2 ⟨.gen (w025671.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (w025671.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem w040872 {d e : ℕ} {f g : ℂ → ℂ} (hf : w858669 v634011 d f) (hg : w858669 v634011 e g) :
    w858669 v634011 (d + e) (fun z => f z * g z) := (w182767 ℂ v634011).2.2.2.2.2.2 d e f g hf hg

theorem w492315 {f g h : ℂ → ℂ} (hf : w858669 v634011 2 f) (hg : w858669 v634011 2 g) (a b : ℂ)
    (e : ∀ z ∈ w099071.v017302, h z = a * f z + b * g z) : w858669 v634011 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (w040872 (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (w040872 (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem w969118 (w271445 : w847787) {f : ℂ → ℂ} (hf : f ∈ w326116) (e : ℂ) : w858669 v634011 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := w057625 (w363085.2 (Or.inr (Or.inl rfl)))
  have Q := w057625 (w363085.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := w057625 (w363085.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := w057625 (w363085.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases w363085.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact w492315 (w040872 P P) (w251131 Q (by omega)) (e * w520537 / 12) (-(e * w520537 / 12)) fun z hz => by
      rw [fd (w271445.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact w492315 (w040872 P Q) (w251131 R (by omega)) (e * w520537 / 3) (-(e * w520537 / 3)) fun z hz => by
      rw [fd (w271445.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact w492315 (w040872 P R) (w040872 Q Q) (e * w520537 / 2) (-(e * w520537 / 2)) fun z hz => by
      rw [fd (w271445.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact w492315 (w040872 P I) (w040872 P I) (-(e * w520537)) 0 fun z hz => by rw [fd (w246035 w271445 hz)]; ring

theorem pre : w704041 v634011 1 (fun z => z.re) := ((w141333 _ _).1 (w057625 (w363085.2 (Or.inl rfl)))).1
theorem w634074 : w704041 v634011 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((w141333 _ _).1 (w057625 (w363085.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem w936609 : w704041 v634011 1 v154339 := .gen (w025671.2 (Or.inl rfl))
theorem w669397 : w704041 v634011 1 v273172 := .gen (w025671.2 (Or.inr (Or.inl rfl)))

theorem w757802 (w271445 : w847787) {h : ℂ → ℝ} (hh : h ∈ w476069) (e : ℂ) : w704041 v634011 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have w713276 : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv w713276).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ w326116, ∀ l : ℂ →L[ℝ] ℝ, w704041 v634011 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((w274395 w271445 hf 1).differentiableOn (by simp)).differentiableAt
        (w755986.mem_nhds hz)).hasFDerivAt).fderiv _) (w969118 w271445 hf e l)
  rcases w025671.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (w938940 (.mul (.mul pre w936609) w936609) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (w938940 (.mul (.mul w634074 w669397) w669397) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem w711580 (w271445 : w847787) : w858669 v634011 4 w099071.w478872 := by
  have Q := w057625 (w363085.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := w057625 (w363085.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (w040872 (w040872 (w040872 Q Q) Q) I l)
  obtain ⟨a1, a2, -, w560602, -⟩ := w271445.1 z hz
  rw [w560602, ← a2, v113116]; field_simp

end w160848.K.w801682
