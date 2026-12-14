import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w749119 {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : w906474 ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma w710913 {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : w069117 ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [w069117]

private lemma w840881 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    w069117 ℝ f z (-v) = -w069117 ℝ f z v := by
  ext i j
  simp [w069117]

private lemma w371070 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    w069117 ℝ (fun y => -f y) z v = -w069117 ℝ f z v := by
  ext i j
  simp [w069117, Matrix.neg_apply, fderiv_fun_neg]

private lemma w313598 {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : w906474 ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (w069117 ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [w069117]

private lemma w829147 {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma w636957 {p r : Type} [Fintype p] (w721042 : w383021) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : w906474 ℝ H {z}) : w906474 ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, w069117 ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * w069117 ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := w721042 ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (w749119 _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (w749119 _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, w710913, w710913]
  simp

private lemma w361843 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (w721042 : w383021) (w315701 : w851666) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : w906474 ℝ H {z}) (w557112 : (Bᵀ * H z * B).det ≠ 0) :
    w906474 ℝ (fun y => w314679 (H y) B) {z} ∧ ∀ v, w069117 ℝ (fun y => w314679 (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * w069117 ℝ H z v * (1 - w314679 (H z) B) := by
  obtain ⟨h1, -, h3⟩ := w721042 ℝ ℂ {z}
  obtain ⟨aG, w327731⟩ := w636957 w721042 B hH
  have w307853 : w906474 ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact w557112
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (w749119 _ _) w307853
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (w749119 _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have w718749 := (w315701 ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG w557112).1
  show w069117 ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    w710913, w710913, w718749, w327731]
  simp only [w314679, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma w412067 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (w721042 : w383021) (w315701 : w851666) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : w906474 ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, w069117 ℝ H z w = H z * w069117 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => w544925 (H u) B) z w = (w314679 (H z) B * w069117 ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := w721042 ℝ ℂ {z}
  obtain ⟨aG, w327731⟩ := w636957 w721042 B hH
  have w372449 := (w829147 B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have w463900 := (hdiff.hasFDerivAt.log w372449.ne').fderiv
  simp only [w544925]
  rw [w463900, FunLike.coe_smul, Pi.smul_apply, (w315701 ℝ ℂ r _ z w aG w372449.ne').2, w327731, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ w372449.ne', one_mul]
  set A := w069117 ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [w314679, Matrix.mul_assoc]

private lemma w179320 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (w721042 : w383021) (w315701 : w851666) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : w906474 ℝ H {z}) (hK : w906474 ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, w069117 ℝ H z w = H z * w069117 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (w314679 (H u) B * w069117 ℝ K u (I * w)).trace) z w =
      (w314679 (H z) B * w069117 ℝ K z (I * w) * (1 - w314679 (H z) B) * w069117 ℝ K z (I * w)).trace +
      (w314679 (H z) B * w069117 ℝ (fun u => w069117 ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := w721042 ℝ ℂ {z}
  have w557112 := (w829147 B hpos hB).det_pos.ne'
  obtain ⟨w656684, w237790⟩ := w361843 w721042 w315701 B hH w557112
  have w435247 := (h2 p p K hK (I * w)).1
  obtain ⟨w243174, w035225⟩ := h1 p p p _ _ w656684 w435247
  rw [w313598 w243174, w035225 z (Set.mem_singleton z), w237790, hHK, Matrix.trace_add]
  congr 1
  simp only [w314679, Matrix.mul_assoc]

private lemma w751170 {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (w069117 ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [w069117, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem w942737 : w423534 := by
  intro w721042 w315701 w267193 p r _ _ _ _ H K B u0 hH hK w000881 hB
  have w588466 : ∀ {F : ℂ → Matrix p p ℝ}, w906474 ℝ F {u0} → ∀ᶠ u in 𝓝 u0, w906474 ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have w597734 := (w588466 hH).and w000881
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => w544925 (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (w314679 (H u) B * w069117 ℝ K u (I * w)).trace := fun w =>
    w597734.mono fun u hu => w412067 w721042 w315701 B hu.1 hu.2.1 hu.2.2 hB w
  have w696855 : (H u0).PosDef := w000881.self_of_nhds.1
  have w803359 := w000881.self_of_nhds.2
  have w114966 : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => w544925 (H u) B) z w) u0 w =
      (w314679 (H u0) B * w069117 ℝ K u0 (I * w) * (1 - w314679 (H u0) B) * w069117 ℝ K u0 (I * w)).trace +
      (w314679 (H u0) B * w069117 ℝ (fun u => w069117 ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, w179320 w721042 w315701 B hH hK w696855 w803359 hB w]
  have w257099 : w069117 ℝ (fun u => w069117 ℝ K u (I * I)) u0 I = -w069117 ℝ (fun u => w069117 ℝ K u (I * 1)) u0 1 := by
    have h2 := ((w721042 ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, w840881]
    rw [w371070, h2]
  have hsym : ∀ w, (H u0 * w069117 ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← w803359 w]
    exact w751170 (w000881.mono fun u hu => hu.1) w
  obtain ⟨w597482, -⟩ := w267193 p r (H u0) _ B w696855 (hsym 1) hB
  obtain ⟨w019127, w512847⟩ := w267193 p r (H u0) _ B w696855 (hsym I) hB
  have w915532 : w183201 (fun u => w544925 (H u) B) u0 =
      (w314679 (H u0) B * w069117 ℝ K u0 (I * 1) * (1 - w314679 (H u0) B) * w069117 ℝ K u0 (I * 1)).trace +
      (w314679 (H u0) B * w069117 ℝ K u0 (I * I) * (1 - w314679 (H u0) B) * w069117 ℝ K u0 (I * I)).trace := by
    simp only [w183201]
    rw [w114966 1, w114966 I, w257099, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨w915532 ▸ add_nonneg w597482 w019127, fun h0 => ?_⟩
  rw [w915532] at h0
  obtain ⟨C, hC⟩ := w512847 (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, w840881, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end w810138.w468798
