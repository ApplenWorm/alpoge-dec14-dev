import Mathlib
import P.M65323
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {𝕜 : Type} [RCLike 𝕜] {E E' m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

theorem w593139 [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜)
    (A : Matrix m n 𝕜) : l A = ∑ i, ∑ j, A i j * l (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem w976008 [Fintype m] [Fintype n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) : AnalyticAt 𝕜 (fun y => l (f y)) x := by
  classical
  simp only [fun y => w593139 l (f y)]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hf i j).fun_mul analyticAt_const

theorem w232046 [Fintype m] [Fintype n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) x) (z : E) :
    fderiv 𝕜 (fun y => l (f y)) x z = l (w069117 𝕜 f x z) := by
  classical
  have h : HasFDerivAt (fun y => ∑ i, ∑ j, f y i j * l (single i j 1))
      (∑ i, ∑ j, l (single i j 1) • fderiv 𝕜 (fun y => f y i j) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (hf i j).hasFDerivAt.mul_const _
  simp only [fun y => w593139 l (f y)]
  rw [h.fderiv, w593139 l (w069117 𝕜 f x z)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w069117, of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w540840 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (L : Submodule K V) (v : V)
    (h : ∀ l : V →ₗ[K] K, (∀ a ∈ L, l a = 0) → l v = 0) : v ∈ L :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L v).1 fun l hl =>
    h l ((Submodule.mem_dualAnnihilator l).1 hl)

theorem w268696 [Fintype m] [Fintype n] (L : Submodule 𝕜 (Matrix m n 𝕜)) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) x) (c : Matrix m n 𝕜) (h : ∀ᶠ y in 𝓝 x, f y - c ∈ L)
    (z : E) : w069117 𝕜 f x z ∈ L := by
  refine w540840 L _ fun l hl => ?_
  have : (fun y => l (f y)) =ᶠ[𝓝 x] fun _ => l c := h.mono fun y hy => by
    have := hl _ hy
    rwa [map_sub, sub_eq_zero] at this
  rw [← w232046 l hf, this.fderiv_eq]
  simp

theorem w716633 {f : E → Matrix m n 𝕜} {φ : E' → E} {x : E'}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) (φ x)) (hφ : DifferentiableAt 𝕜 φ x) (z : E') :
    w069117 𝕜 (fun y => f (φ y)) x z = w069117 𝕜 f (φ x) (fderiv 𝕜 φ x z) := by
  ext i j
  simp only [w069117, of_apply]
  rw [show (fun y => f (φ y) i j) = (fun y => f y i j) ∘ φ from rfl, fderiv_comp x (hf i j) hφ]
  rfl

theorem w741565 {f f' : E → Matrix m n 𝕜} {x : E} (h : ∀ᶠ y in 𝓝 x, f y = f' y) (z : E) :
    w069117 𝕜 f x z = w069117 𝕜 f' x z := by
  ext i j
  simp only [w069117, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (f := fun y => f' y i j) (h.mono fun y hy => by simp only [hy])]
end

end w810138.w468798
