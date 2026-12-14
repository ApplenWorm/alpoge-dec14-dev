import Mathlib

set_option autoImplicit false
namespace w675311.w776185.w360033
open Metric MeasureTheory Set
open scoped ContDiff

section
variable {S V : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem w310048 (φ : S → V) (h : ∀ (a : ℂ) u u', φ (a • u + u') = a • φ u + φ u') {C : ℝ} (b : ∀ u, ‖φ u‖ ≤ C * ‖u‖) :
    ∃ T : S →L[ℂ] V, ∀ u, T u = φ u := by
  have z : φ 0 = 0 := norm_le_zero_iff.1 (by simpa using b 0)
  exact ⟨LinearMap.mkContinuous ⟨⟨φ, fun u u' => by simpa using h 1 u u'⟩, fun a u => by simpa [z] using h a u 0⟩ C b, fun _ => rfl⟩

theorem w917848 [FiniteDimensional ℂ V] {Y : Type} [PseudoMetricSpace Y] {m : ℕ} {A : Fin m → Set Y} (hA : ∀ l, IsCompact (A l))
    (T : Fin m → Y → S →L[ℂ] V) {C : Fin m → ℝ} (C0 : ∀ l, 0 ≤ C l) (w994276 : ∀ l u y y', ‖T l y u - T l y' u‖ ≤ C l * ‖u‖ * dist y y')
    {p : S → ℝ} {D δ : ℝ} (w109557 : 0 ≤ D) (hp : ∀ u (B : ℝ), 0 ≤ B → (∀ l, ∀ y ∈ A l, ‖T l y u‖ ≤ B) → p u ≤ D * B) (δ0 : 0 < δ) :
    ∃ (r : ℕ) (F : S →L[ℂ] (Fin r → ℂ)), ∀ u, p u ≤ δ * ‖u‖ + ‖F u‖ := by
  obtain ⟨η, w512593, hη⟩ : ∃ η > (0 : ℝ), D * η ≤ δ := ⟨δ / (D + 1), by positivity, by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith⟩
  choose t _ w785716 ht using fun l => finite_cover_balls_of_compact (hA l) (e := η / (C l + 1)) (by have := C0 l; positivity)
  letI := fun l => (w785716 l).fintype
  let F : S →L[ℂ] ((Σ l, t l) → V) := ContinuousLinearMap.pi fun i => T i.1 i.2
  let e : ((Σ l, t l) → V) ≃L[ℂ] (Fin (Module.finrank ℂ ((Σ l, t l) → V)) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  refine ⟨_, ((D * ‖e.symm.toContinuousLinearMap‖ : ℝ) : ℂ) • (e.toContinuousLinearMap ∘L F), fun u =>
    (hp u (η * ‖u‖ + ‖F u‖) (by positivity) fun l y hy => ?_).trans ?_⟩
  · obtain ⟨y', m', d⟩ := mem_iUnion₂.1 (ht l hy)
    have c := C0 l
    have d' : dist y y' * (C l + 1) ≤ η := (le_div_iff₀ (by positivity)).1 (mem_ball.1 d).le
    have a := norm_add_le (T l y u - T l y' u) (T l y' u)
    have b : ‖T l y' u‖ ≤ ‖F u‖ := norm_le_pi_norm (F u) ⟨l, y', m'⟩
    rw [sub_add_cancel] at a
    nlinarith [w994276 l u y y', mul_le_mul_of_nonneg_right d' (norm_nonneg u), mul_nonneg (dist_nonneg (x := y) (y := y')) (norm_nonneg u)]
  · have a : ‖F u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (F u)‖ := by simpa using e.symm.toContinuousLinearMap.le_opNorm (e (F u))
    change _ ≤ _ + ‖((D * ‖e.symm.toContinuousLinearMap‖ : ℝ) : ℂ) • e (F u)‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left a w109557, mul_le_mul_of_nonneg_right hη (norm_nonneg u)]
end

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem w994276 {g : (Fin n → ℂ) → V} (h : ContDiff ℝ ∞ g) {C : ℝ} (b : ∀ y, ‖fderiv ℝ g y‖ ≤ C) (y y' : Fin n → ℂ) :
    ‖g y - g y'‖ ≤ C * dist y y' := by
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => h.differentiable (by simp) z) (fun z _ => b z) trivial trivial

theorem v036057 {A : Set (Fin n → ℂ)} (hA : IsCompact A) {χ h : (Fin n → ℂ) → ℝ} (z : ∀ y ∉ A, χ y = 0) {M X b : ℝ} (hM : ∀ y ∈ A, ‖χ y‖ ≤ M)
    {r : (Fin n → ℂ) → V} (c : ContinuousOn h A) (hr : ∀ y ∈ A, ‖r y‖ ≤ h y) (w214124 : 0 ≤ X) (w277002 : 0 ≤ b) (i : ∫ y in A, h y ^ 2 ≤ X * b ^ 2) :
    Real.sqrt (∫ y, ‖χ y • r y‖ ^ 2) ≤ Real.sqrt (M ^ 2 * X) * b := by
  have a : ∫ y, ‖χ y • r y‖ ^ 2 ≤ M ^ 2 * ∫ y in A, h y ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) (fun y hy => by simp [z y hy]), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (((c.pow 2).integrableOn_compact hA).const_mul _)
      ((ae_restrict_iff' hA.measurableSet).2 (ae_of_all _ fun y hy => ?_))
    dsimp only
    rw [← mul_pow, norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hM y hy) (hr y hy) (norm_nonneg _) ((norm_nonneg _).trans (hM y hy))) 2
  refine (Real.sqrt_le_sqrt (a.trans (mul_le_mul_of_nonneg_left i (sq_nonneg M)))).trans_eq ?_
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq w277002]

theorem w220534 (A : Set (Fin n → ℂ)) (B : ℝ) : ∫ _ in A, B ^ 2 ≤ volume.real A * B ^ 2 := (setIntegral_const _).le

end w675311.w776185.w360033
