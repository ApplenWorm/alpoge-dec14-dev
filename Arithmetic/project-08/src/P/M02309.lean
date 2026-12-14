module
public import P.M10924

@[expose] public section

namespace w387988

open PowerSeries Complex Filter Topology

private theorem w697251 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (w186983 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [w186983, coeff_mk]

private theorem w173906 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s + g s) = w186983 f + w186983 g := by
  ext n
  rw [map_add, w697251, w697251, w697251,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem w808539 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s - g s) = w186983 f - w186983 g := by
  ext n
  rw [map_sub, w697251, w697251, w697251,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem w493340 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s * g s) = w186983 f * w186983 g := by
  ext n
  rw [w697251, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [w697251, w697251]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem w416433 (c : ℂ) : w186983 (fun _ ↦ c) = C c := by
  ext n
  rw [w697251, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem w342942 : w186983 (fun s ↦ s) = X := by
  ext n
  rw [w697251, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem w186980 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    w186983 (fun s ↦ f s ^ n) = w186983 f ^ n := by
  induction n with
  | zero => simpa using w416433 1
  | succ n ih =>
    simp only [pow_succ]
    rw [w493340 (by fun_prop) hf, ih]

private theorem w907904 (f : ℂ → ℂ) :
    w186983 (deriv f) = d⁄dX (w186983 f) := by
  ext n
  rw [coeff_derivative, w697251, w697251, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem w404209 {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    w186983 f = 0 := by
  ext n
  rw [w697251, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem w871283 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : w186983 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [w697251, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem w184584 {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (w908484 : ∀ᶠ s in 𝓝 0, w657784 j₀ ψ s = 0) :
    w650034 j₀ u (w186983 ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : w186983 (w657784 j₀ ψ) = 0 := w404209 w908484
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, w697251]
    simp [h0]
  · rw [w697251]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change w186983 (fun s ↦ w657784 j₀ ψ s) = _
    simp only [w657784]
    repeat (first | rw [w808539] | rw [w173906] | rw [w493340] |
      rw [w186980] | rw [w416433] | rw [w342942] |
      rw [w907904])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem w467854 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      w186983 (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + w186983 ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [w416433]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [w173906 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : w186983 (fun s ↦ j₀ + s) = C j₀ + X :=
        (w173906 analyticAt_const analyticAt_id).trans
          (by rw [w416433]; exact congrArg (C j₀ + ·) w342942)
      rw [w493340 hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : w186983 (fun s ↦ j₀ + ψ s) = C j₀ + w186983 ψ :=
        (w173906 analyticAt_const hψ).trans (by rw [w416433])
      rw [w493340 hp.1 (by fun_prop), hp.2, hy]

theorem w354403 {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + w186983 ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := w467854 (j₀ := j₀) hψ A
  exact w871283 ha (ht.trans h)

end w387988
