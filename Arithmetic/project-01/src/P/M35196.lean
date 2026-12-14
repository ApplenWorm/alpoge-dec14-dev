import Mathlib
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w928675
variable {n N k : ℕ}

theorem w263555 {x : Fin N → ℂ} (h : x ≠ 0) : star x ⬝ᵥ x ≠ 0 := mt dotProduct_star_self_eq_zero.1 h

theorem v957874 {x x' : Fin N → ℂ} (h : x' ≠ 0) (e : ∀ i j, x i * star (x j) / (star x ⬝ᵥ x) = x' i * star (x' j) / (star x' ⬝ᵥ x')) : ∃ c : ℂ, x' = c • x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have a : star (x' j) ≠ 0 := star_ne_zero.2 hj
  have b := w263555 h
  refine ⟨star (x j) / (star x ⬝ᵥ x) * (star x' ⬝ᵥ x') / star (x' j), funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a, ← (eq_div_iff b).1 (e i j)]
  ring

theorem v870094 {γ γ' : ℝ → Fin N → ℂ} {V V' : Fin N → ℂ} {s : ℂ} (h : HasDerivAt γ V 0) (h' : HasDerivAt γ' V' 0) (n' : γ' 0 ≠ 0) (z : γ' 0 = s • γ 0)
    (e : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i j, γ τ i * star (γ τ j) / (star (γ τ) ⬝ᵥ γ τ) = γ' τ i * star (γ' τ j) / (star (γ' τ) ⬝ᵥ γ' τ)) : ∃ a : ℂ, V' = s • V + a • γ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (right_ne_zero_of_smul (z.symm.trans_ne n'))
  have hi' : γ 0 i ≠ 0 := hi
  have d := ((hasDerivAt_pi.1 h' i).fun_div (hasDerivAt_pi.1 h i) hi').fun_smul h
  have u : γ' =ᶠ[𝓝 0] fun τ => (γ' τ i / γ τ i) • γ τ := by
    filter_upwards [e, h'.continuousAt.eventually_ne n', (hasDerivAt_pi.1 h i).continuousAt.eventually_ne hi'] with τ a b c
    obtain ⟨l, hl⟩ := v957874 b a
    rw [hl, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ c]
  refine ⟨_, (h'.unique (d.congr_of_eventuallyEq u)).trans (congrArg (· • V + _) ?_)⟩
  rw [z, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi']

variable {D : Set ((Fin n → ℂ) × (Fin k → ℂ))} {φ : (Fin n → ℂ) × (Fin k → ℂ) → Fin n → ℂ} {P : (Fin n → ℂ) × (Fin k → ℂ) → Fin N → ℂ} {y : Fin n → ℂ} {t : Fin k → ℂ}

theorem v477196 (a : AnalyticAt ℂ P (y, t)) (w : Fin n → ℂ) : fderiv ℂ (fun y' => P (y', t)) y w = fderiv ℂ P (y, t) (w, 0) :=
  DFunLike.congr_fun (a.differentiableAt.hasFDerivAt.comp (f := fun y' => (y', t)) y (hasFDerivAt_prodMk_left y t)).fderiv w

theorem w138151 (s : ContDiffOn ℝ ∞ φ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, q.2) ∧ P (φ q, q.2) ≠ 0) (F : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (hF : ∀ x u u', F x u u' = star u' ⬝ᵥ u / (star x ⬝ᵥ x) - star x ⬝ᵥ u * (star u' ⬝ᵥ x) / (star x ⬝ᵥ x) ^ 2) (b b' : (Fin n → ℂ) × (Fin k → ℂ)) :
    ContinuousOn (fun q => F (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) b) (fderiv ℂ P (φ q, q.2) b')) D := fun q hq => by
  have r : ContinuousWithinAt (fun q => (φ q, q.2)) D q := (s.continuousOn q hq).prodMk continuousWithinAt_snd
  have x := (a q hq).1.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, q.2)) r
  have u := fun b => (((a q hq).1.fderiv.continuousAt.clm_apply continuousAt_const (g := fun _ => b))).comp_continuousWithinAt (f := fun q => (φ q, q.2)) r
  have m : ∀ {f g : _ → Fin N → ℂ}, ContinuousWithinAt f D q → ContinuousWithinAt g D q → ContinuousWithinAt (fun q => star (f q) ⬝ᵥ g q) D q := fun u v =>
    ((continuous_fst.star.dotProduct continuous_snd).continuousAt.comp_continuousWithinAt (u.prodMk v) :)
  simp only [hF]
  exact ((m (u b') (u b)).div (m x x) (w263555 (a q hq).2)).sub (((m x (u b)).mul (m (u b') x)).div ((m x x).pow 2) (pow_ne_zero 2 (w263555 (a q hq).2)))

variable (o : IsOpen D) (s : ContDiffOn ℝ ∞ φ D) (m : (y, t) ∈ D)
include o m
theorem w130823 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D := (Continuous.prodMk_left t).continuousAt.eventually_mem (o.mem_nhds m)
theorem w300128 (v : Fin k → ℂ) : ∀ᶠ τ in 𝓝 (0 : ℝ), (y, t + τ • v) ∈ D :=
  ContinuousAt.eventually_mem (f := fun τ : ℝ => (y, t + τ • v)) (by fun_prop) (o.mem_nhds (by simpa using m))
include s
theorem w347583 {e : (Fin n → ℂ) → Fin n → ℂ} (h : ∀ y, (y, t) ∈ D → e y = φ (y, t)) : ContDiffAt ℝ ∞ e y :=
  ((s.contDiffAt (o.mem_nhds m)).comp y (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq ((w130823 o m).mono h)
theorem w727134 (a : AnalyticAt ℂ P (φ (y, t), t)) (v : Fin k → ℂ) : HasDerivAt (fun τ : ℝ => P (φ (y, t + τ • v), t + τ • v))
    (fderiv ℂ P (φ (y, t), t) (0, v) + fderiv ℂ (fun y' => P (y', t)) (φ (y, t)) (fderiv ℝ φ (y, t) (0, v))) 0 := by
  have l : HasDerivAt (fun τ : ℝ => t + τ • v) v 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add t
  have f := ((s.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) y).prodMk l) (by simp)
  have g := (a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (f.prodMk l) (by simp)
  rw [v477196 a, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact g
variable (e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)) (h : ∀ y, (y, t) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) (v : Fin k → ℂ)
include h
theorem w926364 : ContDiffAt ℝ ∞ (fun y' => fderiv ℝ φ (e.symm y', t) (0, v)) (φ (y, t)) := by
  have l := e.left_inv (h y m).1
  have f := (w347583 o s m (e := fun y => φ (y, t)) fun _ _ => rfl).differentiableAt (by simp)
  have i : ContDiffAt ℝ ∞ e.symm (e y) := e.contDiffAt_symm (f₀' := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ (h y m).2.2.ne') (e.map_source (h y m).1)
    (by rw [l, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact f.hasFDerivAt.congr_of_eventuallyEq ((w130823 o m).mono fun y a => (h y a).2.1))
    (by rw [l]; exact w347583 o s m fun y a => (h y a).2.1)
  have g : ContDiffAt ℝ ∞ (fderiv ℝ φ) (e.symm (e y), t) := by
    rw [l]
    exact (s.contDiffAt (o.mem_nhds m)).fderiv_right (by simp)
  rw [← (h y m).2.1]
  exact (g.comp (e y) (i.prodMk contDiffAt_const)).clm_apply contDiffAt_const
theorem v308409 : (∀ᶠ y' in 𝓝 (φ (y, t)), ∃ z, (z, t) ∈ D ∧ φ (z, t) = y') ∧ fderiv ℝ (fun y' => fderiv ℝ φ (e.symm y', t) (0, v)) (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y =
    fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  constructor
  · rw [← (h y m).2.1, ← e.map_nhds_eq (h y m).1, eventually_map]
    exact (w130823 o m).mono fun z a => ⟨z, a, (h z a).2.1.symm⟩
  · have f := (w347583 o s m (e := fun y => φ (y, t)) fun _ _ => rfl).differentiableAt (by simp)
    refine (fderiv_comp y (f := fun y => φ (y, t)) ((w926364 o s m e h v).differentiableAt (by simp)) f).symm.trans (EventuallyEq.fderiv_eq ((w130823 o m).mono fun z a => ?_))
    simp only [Function.comp, ← (h z a).2.1, e.left_inv (h z a).1]
omit o s m h in
theorem w507944 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (j X Y : V →L[ℝ] V) :
    (1 / 2 : ℝ) • (X + Y + j ∘L (X + Y) ∘L j) = (1 / 2 : ℝ) • (X + j ∘L X ∘L j) + (1 / 2 : ℝ) • (Y + j ∘L Y ∘L j) := by
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
  abel
end w675311.w776185.w928675
