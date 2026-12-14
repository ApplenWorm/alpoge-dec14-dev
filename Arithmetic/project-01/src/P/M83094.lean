import P.M20449
import P.M94713

noncomputable section

open Matrix Topology w341306 Filter MeasureTheory MvPolynomial

namespace w675311.w776185.w387822

variable {n N r : ℕ}

theorem w528749 (D : w361255) (Z : w990568 n) (x : Z.M) : (∀ Ω : Z.M → ℂ, w229792 Ω (chartAt (E n) x) (chartAt (E n) x x) = Ω x) ∧
    ∀ γ : Z.M → w427199 n, w646849 γ (chartAt (E n) x) (chartAt (E n) x x) = γ x := by
  have j : v511422 (.id ℝ (E n)) = 1 := by
    ext i j
    simp [v511422, Pi.single_apply, one_apply]
  simp [w229792, w646849, pull, ((D n Z).2.1 x).1, j]

theorem v046139 (L : w056416) {Z : w990568 n} {γ : Fin r → Z.M → w427199 n} {c : w289150 n Z.M} {y : E n} (h : ∀ i, ∃ θ, w693941 (w646849 (γ i) c) θ y) :
    ContinuousAt (w646849 (fun x => ∑ i, γ i x) c) y := by
  obtain ⟨m, ⟨G⟩⟩ := L.w979360 n
  have : w646849 (fun x => ∑ i, γ i x) c = fun y => ∑ i, w646849 (γ i) c y := by
    ext1 y
    simp [w646849, pull, Finset.mul_sum, Finset.sum_mul]
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨θ, h⟩ := h i
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 _ θ y h).self_of_nhds.1 j k).continuousAt

theorem w107538 {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) (f : w704041 N) :
    ∃ A, HasFDerivAt (𝕜 := ℂ) (fun z => eval (q z) f) A y ∧ ∀ w, A w = ∑ i, eval (q y) (pderiv i f) * fderiv ℂ q y w i := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa using hasFDerivAt_const a y, by simp⟩
  | add f g a b =>
    obtain ⟨A, a, a'⟩ := a
    obtain ⟨B, b, b'⟩ := b
    exact ⟨A + B, by simpa using a.fun_add b, fun w => by simp [a', b', add_mul, Finset.sum_add_distrib]⟩
  | mul_X f i a =>
    obtain ⟨A, a, a'⟩ := a
    refine ⟨_, by simpa only [map_mul, eval_X] using a.fun_mul (hasFDerivAt_pi'.1 h.hasFDerivAt i), fun w => ?_⟩
    simp [a', add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite (eval (q y)), mul_assoc]

theorem v833398 {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) {I : Ideal (w704041 N)} {l : Fin N}
    (e : ∀ᶠ z in 𝓝 y, w662836 I (RingHom.id ℂ) (q z) ∧ q z l = 1) (a : Fin n) : v078156 q y a ∈ w675311.v466447 I (RingHom.id ℂ) (q y) ∧ v078156 q y a l = 0 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨A, b, c⟩ := w107538 h f
    have : A = 0 := b.unique ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.1.2 f hf))
    exact (c _).symm.trans (by rw [this]; rfl)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 h.hasFDerivAt l).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.2))) _

theorem v658004 {a b e : ℕ} {I : Ideal (w704041 N)} {γ} (h : w487496 n a b e I γ) {x : E N} (hx : w662836 I (RingHom.id ℂ) x) :
    ∃ T : Submodule ℂ (E N), Module.finrank ℂ T = n + 1 ∧ ∀ w, w ∈ T ↔ w ∈ w675311.v466447 I (RingHom.id ℂ) x := by
  obtain ⟨w, c, p, q, -⟩ := h.2 ℂ (RingHom.id ℂ) x hx.1 hx.2
  exact ⟨_, (finrank_span_eq_card p).trans (Fintype.card_fin _), fun w => q ▸ Iff.rfl⟩

theorem int (L : w175199) {Z : w990568 n} {μ : Measure Z.M} (v : Z.w188144 μ) {f g : Z.M → ℝ} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w085608 : ∀ x, 0 ≤ f x)
    (c : Continuous fun x => g x / (Z.g x).det.re) (h : ∀ x, f x ≤ b * s ^ 2 * g x) :
    ∫ x, f x / (Z.g x).det.re ∂μ ≤ (a + b * |∫ x, g x / (Z.g x).det.re ∂μ|) * s ^ 2 := by
  have := v.1
  have p := fun x => (((L n).2.1 _ (Z.pos x)).1).le
  calc _ ≤ ∫ x, b * s ^ 2 * (g x / (Z.g x).det.re) ∂μ := integral_mono_of_nonneg (.of_forall fun x => div_nonneg (w085608 x) (p x))
        ((c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        (.of_forall fun x => (div_le_div_of_nonneg_right (h x) (p x)).trans_eq (mul_div_assoc _ _ _))
    _ ≤ b * s ^ 2 * |∫ x, g x / (Z.g x).det.re ∂μ| := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg ha (sq_nonneg s)]

end w675311.w776185.w387822
