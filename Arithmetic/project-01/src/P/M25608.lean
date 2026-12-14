import P.M99354
import P.M49013
import P.M32615
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185
namespace w261417
variable {n : ℕ}

theorem v233583 {θ : E n → Fin n → ℂ} {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (hθ : ContDiffAt ℝ ∞ θ (τ y))
    (j : Fin n) (v : E n) : fderiv ℝ (fun z => (θ (τ z) ᵥ* v511422 (fderiv ℝ τ z)) j) y v =
      ∑ i, (θ (τ y) i * fderiv ℝ (fderiv ℝ τ) y v (Pi.single j 1) i +
        fderiv ℝ τ y (Pi.single j 1) i * fderiv ℝ (fun z => θ z i) (τ y) (fderiv ℝ τ y v)) := by
  have h1 : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ i, HasFDerivAt (fun z => θ (τ z) i) (fderiv ℝ (fun z => θ z i) (τ y) ∘L fderiv ℝ τ y) y := fun i =>
    HasFDerivAt.comp y (g := fun z => θ z i) ((contDiffAt_pi.1 hθ i).differentiableAt (by simp)).hasFDerivAt h1
  have h4 : ∀ i, HasFDerivAt (fun z => fderiv ℝ τ z (Pi.single j 1) i)
      ((w833574 i ∘L ContinuousLinearMap.apply ℝ (E n) (Pi.single j 1 : E n)) ∘L fderiv ℝ (fderiv ℝ τ) y) y := fun i =>
    (w833574 i ∘L ContinuousLinearMap.apply ℝ (E n) (Pi.single j 1 : E n)).hasFDerivAt.comp y h2
  have h5 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h3 i).mul (h4 i)
  have e : fderiv ℝ (fun z => (θ (τ z) ᵥ* v511422 (fderiv ℝ τ z)) j) y = _ := h5.fderiv
  rw [e, ContinuousLinearMap.sum_apply]
  rfl

theorem w608912 {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (h : w608761 τ y) (v w : E n) :
    fderiv ℝ (fderiv ℝ τ) y (I • w) v = I • fderiv ℝ (fderiv ℝ τ) y w v := by
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have s := (hτ.isSymmSndFDerivAt (by simp)).eq
  rw [s (I • w) v, s w v]
  have a : HasFDerivAt (fun z => fderiv ℝ τ z (I • w)) _ y :=
    (ContinuousLinearMap.apply ℝ (E n) (I • w)).hasFDerivAt.comp y h2
  have b : HasFDerivAt (fun z => I • fderiv ℝ τ z w) _ y :=
    ((ContinuousLinearMap.apply ℝ (E n) w).hasFDerivAt.comp y h2).const_smul I
  have e : (fun z => fderiv ℝ τ z (I • w)) =ᶠ[𝓝 y] fun z => I • fderiv ℝ τ z w :=
    Eventually.mono (p := fun t => DifferentiableAt ℂ τ t) h fun z hz => v804937.v957874 hz w
  exact congrArg (· v) (a.unique (b.congr_of_eventuallyEq e))

theorem w301667 (φ : E n → ℂ) (y w : E n) :
    fderiv ℝ φ y w = ∑ k, (w044465 k φ y * w k + v024928 k φ y * starRingEnd ℂ (w k)) := by
  rw [v014580.w676138, ContinuousLinearMap.sum_apply]
  rfl

theorem v224196 {φ : E n → ℂ} {y : E n} {k : Fin n} {a b : ℂ} (h1 : fderiv ℝ φ y (Pi.single k 1) = a + b)
    (h2 : fderiv ℝ φ y (Pi.single k I) = I * a - I * b) : v024928 k φ y = b ∧ w044465 k φ y = a := by
  rw [v024928, w044465, h1, h2]
  simp only [smul_eq_mul]
  constructor
  · linear_combination ((a - b) / 2) * I_mul_I
  · linear_combination (-(a - b) / 2) * I_mul_I

theorem both {θ : E n → Fin n → ℂ} {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (h : w608761 τ y)
    (hθ : ContDiffAt ℝ ∞ θ (τ y)) (j k : Fin n) :
    v024928 k (fun z => (θ (τ z) ᵥ* v511422 (fderiv ℝ τ z)) j) y = (∑ i, ∑ l, fderiv ℝ τ y (Pi.single j 1) i *
      v024928 l (fun z => θ z i) (τ y) * starRingEnd ℂ (fderiv ℝ τ y (Pi.single k 1) l)) ∧
    w044465 k (fun z => (θ (τ z) ᵥ* v511422 (fderiv ℝ τ z)) j) y =
      ∑ i, θ (τ y) i * fderiv ℝ (fderiv ℝ τ) y (Pi.single k 1) (Pi.single j 1) i + ∑ i, ∑ l,
        fderiv ℝ τ y (Pi.single j 1) i * w044465 l (fun z => θ z i) (τ y) * fderiv ℝ τ y (Pi.single k 1) l := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have d : DifferentiableAt ℂ τ y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ τ t) h
  refine v224196 ?_ ?_
  · rw [v233583 hτ hθ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w301667, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  · rw [v233583 hτ hθ, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, e, w608912 hτ h,
      v804937.v957874 d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w301667, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun l _ => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
      ring

end w261417

theorem w588979 : w056416 → w883078 := fun L n g θ τ y₀ h p => by
  have c : ContinuousAt τ y₀ := (v804937.v275329 L.w160042 h).continuousAt
  filter_upwards [eventually_eventually_nhds.2 (show ∀ᶠ t in 𝓝 y₀, DifferentiableAt ℂ τ t from h), c.eventually p]
    with y hy q
  have s : ContDiffAt ℝ ∞ τ y := v804937.v275329 L.w160042 hy
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨?_, ?_⟩⟩
  · refine ContDiffAt.sum (s := Finset.univ) (f := fun i z => θ (τ z) i * fderiv ℝ τ z (Pi.single j 1) i) fun i _ => ?_
    exact (contDiffAt_pi.1 (q.1.comp y s) i).mul
      (contDiffAt_pi.1 ((s.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const) i)
  · rw [(w261417.both s hy q.1 j k).1, Finset.sum_comm]
    simp only [pull, Matrix.mul_apply, Finset.sum_mul, (q.2 _ _).1]
    rfl
  · rw [(w261417.both s hy q.1 j k).2, (w261417.both s hy q.1 k j).2, (s.isSymmSndFDerivAt (by simp)).eq (Pi.single k 1),
      Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
    rw [(q.2 l i).2]
    ring

end w675311.w776185
