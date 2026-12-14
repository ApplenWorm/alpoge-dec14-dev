import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747.w797929

open w439130.w772194 w439130.w772194.v795747

variable {N n : ℕ}

def v969489 (q : v506607 N → ℝ) (j k : Fin N) : ℂ :=
  ((q (w984732 j + w984732 k) - q (w984732 j - w984732 k) : ℝ) : ℂ) / 4 -
    I * ((q (w984732 j + I • w984732 k) - q (w984732 j - I • w984732 k) : ℝ) : ℂ) / 4

theorem w542179 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (v969489 fun V => w098123 A V) = A := by
  have key : ∀ w : v506607 N, ((w098123 A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [w098123]
    · simpa [w098123] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, v969489, Complex.ofReal_sub, key]
  simp [w984732, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma w069511 : ContDiff ℝ 2 (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem w366188 (hL : w566298) (w501723 : w915377) (C : w109341 N n) (δ : ℝ) {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.v489398 δ φ y V = w098123 A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, w205586⟩ := hL.1 N (fun z => Real.log (w142498 z)) y
    (w069511.contDiffAt.log (w584023 hy0).ne')
  obtain ⟨L, w998525, w549564⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.w290733 y)).IsHermitian := (C.w228863.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.w290733 y) - (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add w998525, fun V => ?_⟩
  rw [w109341.v489398, ← (((w501723 N 0).2 y hy0).2 V).1, w205586, w549564]
  simp only [w098123, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem w859051 (C : w109341 N n) (δ : ℝ) {φ : v506607 N → ℝ} (hφ : v935088 φ) (V : v506607 N) :
    ContinuousOn (fun y => C.v489398 δ φ y V) C.w715738 := by
  have hsub : C.w715738 ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.w290733 y i j) C.w715738 := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.w228863.1)
  have hK : ContinuousOn (fun y => w098123 (Matrix.of (C.w290733 y)) V) C.w715738 := by
    unfold w098123 Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (w142498 : v506607 N → ℝ) := w069511.continuous
  have hF : ContinuousOn (fun y => w189011 y V) C.w715738 := by
    unfold w189011
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (w584023 hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => w292380 φ y V) C.w715738 := by
    unfold w292380
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold w109341.v489398
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end w439130.w772194.v795747.w797929
