import P.M37608

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w645604

variable {N : ℕ}

noncomputable def w259989 (i : Fin N × Fin N × Bool) (y : v506607 N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / w142498 y

private theorem w124187 (c : ℂ) (y : v506607 N) : w142498 (c • y) = ‖c‖ ^ 2 * w142498 y := by
  simp [w142498, Finset.mul_sum, mul_pow]

private theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem w970712 (y : v506607 N) (k : Fin N) : ‖y k‖ ^ 2 ≤ w142498 y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem w069511 : ContDiff ℝ ∞ (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem w073126 (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : v506607 N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : v506607 N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem w069216 (i : Fin N × Fin N × Bool) : v935088 (w259989 i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((w073126 i).contDiffAt.div (f := fun y : v506607 N => _) w069511.contDiffAt
      (w584023 (by simpa using hy)).ne').contDiffWithinAt
  · unfold w259989
    rw [w124187]
    have w009678 : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ w009678]

theorem w609862 (i : Fin N × Fin N × Bool) (y : v506607 N) : |w259989 i y| ≤ 1 := by
  unfold w259989
  rcases eq_or_ne y 0 with rfl | hy
  · simp [w142498]
  have hp := w584023 hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := w970712 y i.1
  have h2 := w970712 y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem w224051 (y : v506607 N) (hy : y ≠ 0) : ∑ k, w259989 (k, k, false) y = 1 := by
  unfold w259989
  rw [← Finset.sum_div, div_eq_one_iff_eq (w584023 hy).ne']
  unfold w142498
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem w533785 (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem w804721 (x w y : v506607 N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * w259989 i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / w142498 y := by
  unfold w259989
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), w533785]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem w075917 (x w : v506607 N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * w259989 i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * w259989 i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [w804721, hw]
    simp
  intro V
  simp_rw [w804721]
  let A : v506607 N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : v506607 N →L[ℝ] ℂ)
  let B : v506607 N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : v506607 N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := w584023 hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have w728137 := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x w728137
  have hinv : DifferentiableAt ℝ (fun y => (w142498 y)⁻¹) x :=
    ((w069511.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have w446516 := hnum.mul hinv.hasFDerivAt
  have w990265 : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / w142498 y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (w142498 y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [w990265, w446516.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (w142498 x : ℂ) := by
    simp only [dotProduct, w142498, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem w108021 {m : ℕ} (v : Fin m → v506607 N) (w573381 : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : v506607 N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have w908846 : (Matrix.of v).row = v := rfl
    rw [w908846, finrank_span_eq_card w573381, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end w439130.w772194.w645604
