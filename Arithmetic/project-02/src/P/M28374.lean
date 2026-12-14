import P.M68059

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w866033
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {f : Fin n → X → ℂ} {h : X → ℂ}

theorem w722891 {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, U.w418478 fun x => A x i j) :
    U.w418478 fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact w573108 fun s _ => w234660 (w268897 _) (w159708 fun i _ => hA _ _)

theorem w581114 (A : v506607 n →L[ℂ] v506607 n) : A.det = (Matrix.of fun i j => A (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

private theorem w086043 {u v : v506607 n → ℂ} {ξ : v506607 n} (hu : DifferentiableAt ℂ u ξ)
    (w573381 : DifferentiableAt ℂ v ξ) (h₀ : v ξ ≠ 0) : HasFDerivAt (fun ζ => u ζ / v ζ)
      ((v ξ)⁻¹ ^ 2 • (v ξ • fderiv ℂ u ξ - u ξ • fderiv ℂ v ξ)) ξ := by
  have h := hu.hasFDerivAt.mul ((hasDerivAt_inv h₀).comp_hasFDerivAt ξ w573381.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

theorem w256866 (pa : w462537) (hU : U.w169128) (hf : ∀ i, U.w418478 (f i)) (hh : U.w418478 h) :
    ∃ K, U.w418478 K ∧ ∀ O σ, U.w166675 O σ → ∀ ξ ∈ O, h (σ ξ) ≠ 0 →
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det = K (σ ξ) * (h (σ ξ))⁻¹ ^ (2 * n) := by
  choose D hD hD' using fun i => pa n X U (f i) hU (hf i)
  obtain ⟨E, hE, w745764⟩ := pa n X U h hU hh
  refine ⟨fun x => (Matrix.of fun i j => h x * D i j x - f i x * E j x).det,
    w722891 fun i j => w695366 (w234660 hh (hD i j)) (w234660 (hf i) (hE j)),
    fun O σ hσ ξ hξ h₀ => ?_⟩
  have hO := hσ.1.mem_nhds hξ
  have hd := hasFDerivAt_pi.2 fun i => w086043 (((hf i).1 O σ hσ).differentiableAt hO)
    ((hh.1 O σ hσ).differentiableAt hO) h₀
  have e : (Matrix.of fun i j => fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ (Pi.single j 1) i) =
      (h (σ ξ))⁻¹ ^ 2 • Matrix.of fun i j => h (σ ξ) * D i j (σ ξ) - f i (σ ξ) * E j (σ ξ) := by
    ext i j
    rw [show fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ = _ from hd.fderiv]
    simp [hD' i O σ hσ ξ hξ j, w745764 O σ hσ ξ hξ j]
  rw [w581114, e, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm]

end w439130.w705092.v776857.w866033
