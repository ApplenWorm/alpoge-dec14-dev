import Mathlib
import P.M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private theorem w812396 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (hc : w906474 ℂ c D)
    (w557112 : ∀ w ∈ D, (c w).det ≠ 0) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hu : a u ∈ D) :
    w069117 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • v407895 c i (a u)) * c (a u) := by
  have hinv : (c (a u))⁻¹ * c (a u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (w557112 _ hu))
  have hrhs : (∑ i, deriv (fun t => a t i) u • v407895 c i (a u)) * c (a u)
      = ∑ i, deriv (fun t => a t i) u • w069117 ℂ c (a u) (Pi.single i 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [v407895, smul_mul_assoc, mul_assoc, hinv, mul_one]
  rw [hrhs]
  have hda : DifferentiableAt ℂ a u := ha.differentiableAt
  have w573381 : fderiv ℂ a u 1 = ∑ i, deriv (fun t => a t i) u • (Pi.single i 1 : d → ℂ) := by
    rw [fderiv_apply_one_eq_deriv]
    ext k
    rw [deriv_pi (fun i => differentiableAt_pi.1 hda i)]
    simp [Finset.sum_apply, Pi.single_apply]
  ext p q
  have hg : DifferentiableAt ℂ (fun y => c y p q) (a u) := (hc p q (a u) hu).differentiableAt
  have hcomp : (fun y => c (a y) p q) = (fun y => c y p q) ∘ a := rfl
  simp only [w069117, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_comp u hg hda, ContinuousLinearMap.comp_apply, w573381, map_sum]
  simp [map_smul]

theorem w272843 : w700516 := by
  intro w721042 w315701 d n _ _ _ _ c D _ hc w557112
  obtain ⟨h1, h2, h3⟩ := w721042 ℂ (d → ℂ) D
  have hom : ∀ i, v407895 c i = fun w => w069117 ℂ c w (Pi.single i 1) * (c w)⁻¹ := fun _ => rfl
  have w278074 : w906474 ℂ (fun w => (c w)⁻¹) D := (h3 n c hc).2.2 w557112
  refine ⟨fun i => ?_, fun w hw i j => ?_, fun a u ha hu => w812396 c D hc w557112 a u ha hu⟩
  · rw [hom]
    exact (h1 n n n _ _ (h2 n n c hc (Pi.single i 1)).1 w278074).1
  · have w351557 : w906474 ℂ c {w} := fun p q x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hc p q w hw
    have key : ∀ k l : d, w069117 ℂ (v407895 c l) w (Pi.single k 1) =
        w069117 ℂ (fun y => w069117 ℂ c y (Pi.single l 1)) w (Pi.single k 1) * (c w)⁻¹ -
          v407895 c l w * v407895 c k w := by
      intro k l
      rw [hom l, (h1 n n n _ _ (h2 n n c hc (Pi.single l 1)).1 w278074).2 w hw (Pi.single k 1),
        (w315701 ℂ (d → ℂ) n c w (Pi.single k 1) w351557 (w557112 w hw)).1]
      simp only [v407895]
      noncomm_ring
    rw [key i j, key j i, (h2 n n c hc (Pi.single j 1)).2 w hw (Pi.single i 1)]
    noncomm_ring

end w810138.w468798
