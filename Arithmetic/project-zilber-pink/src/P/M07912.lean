import Mathlib
import P.M85231

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open Finset Matrix Complex
open scoped ContDiff Real

theorem v709014 {X : Type} {P : (X → ℂ) → Prop} (hP : ∀ (c : ℂ) f, P f → P fun x => c * f x) (φ : X → ℂ) {B n : ℕ} (hn : n ≤ B)
    {q : ℕ → X → ℂ} (h1 : ∀ k, P (q k)) (h2 : ∀ k, n < k → ∀ x, q k x = 0)
    (h3 : ∀ x, ∑ k ∈ range (B + 1), q k x * φ x ^ k = 0) (h4 : ∃ k x, q k x ≠ 0) :
    ∃ q : ℕ → X → ℂ, (∀ k, P (q k)) ∧ (∀ x, ∑ k ∈ range (B + 1), q k x * φ x ^ k = 0) ∧
      ∃ x, ∑ k ∈ range B, (k + 1) * q (k + 1) x * φ x ^ k ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  have h5 : ∃ k x, q (k + 1) x ≠ 0 := by
    by_contra! h
    obtain ⟨_ | k, x, hx⟩ := h4
    · exact hx (by simpa [sum_range_succ', h] using h3 x)
    · exact hx (h k x)
  obtain ⟨k, x, hx⟩ := h5
  have hk : k + 1 ≤ n := not_lt.1 fun l => hx (h2 _ l x)
  by_cases h : ∀ x, ∑ k ∈ range B, (k + 1) * q (k + 1) x * φ x ^ k = 0
  · exact ih (n - 1) (by omega) (by omega) (q := fun k x => (k + 1) * q (k + 1) x) (fun k => hP _ _ (h1 _))
      (fun k l x => by rw [h2 _ (by omega), mul_zero])
      (fun x => by rw [sum_range_succ, h, h2 _ (by omega), mul_zero, zero_mul, add_zero])
      ⟨k, x, mul_ne_zero (Nat.cast_add_one_ne_zero k) hx⟩
  · exact ⟨q, h1, h3, not_forall.1 h⟩

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem w308310 {f : X → ℂ} (hf : ContDiff ℝ ω f) (h : ∃ x, f x ≠ 0) : Dense {x | f x ≠ 0} := fun x => by
  by_contra hx
  rw [mem_closure_iff_frequently, Filter.not_frequently] at hx
  obtain ⟨y, hy⟩ := h
  exact hy ((contDiff_omega_iff_analyticOnNhd.1 hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ (𝕜 := ℝ)).isPreconnected (Set.mem_univ x) (hx.mono fun _ h => not_not.1 h) (Set.mem_univ y))

theorem w554054 {l m n : Type} [Fintype m] {A : X → Matrix l m ℂ} {B : X → Matrix m n ℂ} {x ξ : X}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x) (i : l) (j : n) :
    fderiv ℝ (fun y => (A y * B y) i j) x ξ =
      ((of fun i j => fderiv ℝ (fun y => A y i j) x ξ) * B x + A x * of fun i j => fderiv ℝ (fun y => B y i j) x ξ) i j := by
  simp only [Matrix.mul_apply, Matrix.add_apply, of_apply, ← sum_add_distrib]
  rw [fderiv_fun_sum fun k _ => (hA i k).fun_mul (hB k j), ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul (hA i k) (hB k j)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem w091882 {f : X → ℂ} {x ξ : X} (hf : DifferentiableAt ℝ f x) (h : f x ≠ 0) :
    fderiv ℝ (fun y => (f y)⁻¹) x ξ = -1 * ((f x)⁻¹ * (f x)⁻¹ * fderiv ℝ f x ξ) := by
  have := ((hasDerivAt_inv h).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  refine (DFunLike.congr_fun this ξ).trans ?_
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem w195244 {x y : X → ℝ} {t ξ : X} (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    ‖fderiv ℝ (fun t => (x t + y t * I : ℂ)) t ξ‖ ≤ |fderiv ℝ x t ξ| + |fderiv ℝ y t ξ| := by
  have := ((ofRealCLM.hasFDerivAt.comp t hx.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp t hy.hasFDerivAt).mul_const I)).fderiv
  refine (congrArg norm (DFunLike.congr_fun this ξ)).trans_le ((norm_add_le _ _).trans_eq ?_)
  simp

theorem w988772 {f : X → ℂ} (h1 : ContDiff ℝ ω fun x => (f x).re) (h2 : ContDiff ℝ ω fun x => (f x).im) : ContDiff ℝ ω f :=
  (funext fun x => re_add_im (f x) : (fun x => ((f x).re + (f x).im * I : ℂ)) = f) ▸
    (ofRealCLM.contDiff.comp h1).add ((ofRealCLM.contDiff.comp h2).mul contDiff_const)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem w247764 {f : E → F} {T : X → E} {t : X} (hf : DifferentiableAt ℂ f (T t)) (hT : DifferentiableAt ℝ T t) (ξ : X) :
    DifferentiableAt ℝ (fun t => f (T t)) t ∧ fderiv ℝ (fun t => f (T t)) t ξ = fderiv ℂ f (T t) (fderiv ℝ T t ξ) :=
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp t hT.hasFDerivAt
  ⟨h.differentiableAt, DFunLike.congr_fun h.fderiv ξ⟩

theorem w701264 [CompleteSpace F] {f : E → F} {T : X → E} (hf : ∀ t, AnalyticAt ℂ f (T t)) (hT : ContDiff ℝ ω T) :
    ContDiff ℝ ω fun t => f (T t) :=
  contDiff_iff_contDiffAt.2 fun t => ((hf t).contDiffAt.restrict_scalars ℝ).comp t hT.contDiffAt
end

variable {g : ℕ}

def v458770 (t : w632472 g → ℝ) : w279396 g → ℂ := fun p => w351761 p t + w281531 p.1.1 p.1.2 t * I

theorem w362200 {R : MvPolynomial (w279396 g) ℂ} (h : ∀ t, MvPolynomial.eval (fun p => cexp (2 * π * I * v458770 t p)) R = 0) : R = 0 := by
  have e : ∀ (u : w279396 g → ℝ) i j, w281531 i j (Sum.elim u 0) = w281531 i j 0 := fun u i j => by
    have a : ∀ i j, v885041 i j (Sum.elim u 0) = v885041 i j 0 := fun i j => by unfold v885041; split_ifs <;> rfl
    have b : ∀ l, v153280 l (Sum.elim u 0) = v153280 (g := g) l 0 := fun l => by unfold v153280; split_ifs <;> rfl
    simp only [w281531, w396367, w221971, Finset.prod_apply, a, b]
  refine MvPolynomial.funext_set
    (fun p => (fun u => cexp (2 * π * I * (w456816 u + w281531 p.1.1 p.1.2 0 * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u hu v w573381 huv => w513494 ?_
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 huv
    have k : w456816 u - w456816 v = n := ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero (by push_cast; linear_combination hn))
    have p : ∀ s : ℝ, 0 < s → 0 < w456816 s := fun s hs => mul_pos (by positivity) (Real.arctan_pos.2 hs)
    have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [p u hu, (abs_lt.1 (w663522 v)).2], by linarith [p v w573381, (abs_lt.1 (w663522 u)).2]⟩
    rw [show n = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast this), Int.cast_zero] at k
    exact sub_eq_zero.1 k
  · choose u _ hu using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (Sum.elim u 0)]
    congr 2
    funext p
    rw [← hu, v458770, e]
    rfl

theorem v010477 {σ : Type} {P : MvPolynomial (Option σ) ℂ} (h0 : P ≠ 0) {b B : ℕ} (hb : P.totalDegree ≤ b) (hB : b ≤ B) :
    ∃ R : ℕ → MvPolynomial σ ℂ, (∀ k, (R k).totalDegree ≤ b) ∧ (∀ k, b < k → R k = 0) ∧ (∃ k, R k ≠ 0) ∧ ∀ x y,
      ∑ k ∈ range (B + 1), MvPolynomial.eval x (R k) * y ^ k = MvPolynomial.eval (fun o => o.elim y x) P := by
  have d : (MvPolynomial.optionEquivLeft ℂ σ P).natDegree ≤ b :=
    (MvPolynomial.natDegree_optionEquivLeft ..).trans_le ((MvPolynomial.degreeOf_le_totalDegree ..).trans hb)
  refine ⟨(MvPolynomial.optionEquivLeft ℂ σ P).coeff, fun k => (MvPolynomial.totalDegree_coeff_optionEquivLeft_le ..).trans hb,
    fun k l => Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l),
    ⟨_, Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 h0)⟩, fun x y => ?_⟩
  rw [MvPolynomial.optionEquivLeft_elim_eval,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (d.trans hB)))]
  simp only [Polynomial.coeff_map]

theorem w138027 {n : Type} [Fintype n] {A B : Matrix n n ℂ} {a b : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b)
    (i j : n) : ‖(A * B) i j‖ ≤ Fintype.card n * (a * b) :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => norm_mul_le_of_le (hA i k) (hB k j)).trans_eq (nsmul_eq_mul ..))

theorem w011361 {G : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ} {S : Matrix (Fin g) (Fin g) ℂ} (hS : Sᵀ = S)
    (hG : Gᵀ * J (Fin g) ℂ * G = J (Fin g) ℂ) {b : ℝ}
    (hb : ∀ i j, ‖(G * fromBlocks 1 (-S) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) i j‖ ≤ b) :
    ∃ G' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ, G * fromBlocks 1 (-S) 0 1 * G' = 1 ∧ ∀ i j, ‖G' i j‖ ≤ 4 * g ^ 2 * b := by
  have w513829 : ∀ i j, ‖J (Fin g) ℂ i j‖ ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have h1 : (fromBlocks 1 (-S) 0 1)ᵀ * J (Fin g) ℂ * fromBlocks 1 (-S) 0 1 = J (Fin g) ℂ := by
    simp [J, fromBlocks_transpose, fromBlocks_multiply, hS]
  generalize (fromBlocks 1 (-S) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) = N at hb h1 ⊢
  refine ⟨-(J (Fin g) ℂ * ((G * N)ᵀ * J (Fin g) ℂ)), mul_eq_one_comm.1 ?_, fun i j => ?_⟩
  · have : (G * N)ᵀ * J (Fin g) ℂ * (G * N) = J (Fin g) ℂ := by
      rw [← h1]; conv_rhs => rw [← hG]
      rw [h1]; simp only [transpose_mul, Matrix.mul_assoc]
    rw [Matrix.neg_mul, Matrix.mul_assoc, this, J_squared, neg_neg]
  · rw [Matrix.neg_apply, norm_neg]
    refine (w138027 w513829 (w138027 (fun i j => hb j i) w513829) i j).trans_eq ?_
    simp; ring

theorem w369879 (S : Matrix (Fin g) (Fin g) ℂ) :
    (fromBlocks 1 (-S) 0 1 * fromBlocks 1 S 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) = 1 := by
  simp [fromBlocks_multiply]

theorem w765042 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Yᵀ = Y) (h' : ∀ m, m ≠ 0 → 0 < m ⬝ᵥ Y *ᵥ m) : Y.PosDef :=
  .of_dotProduct_mulVec_pos (by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]) fun m hm => h' m hm

theorem w587114 (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (i j : Fin g) : (νᵀ * diagonal d * ν) i j = w639108 ν d i j := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply, mul_comm (ν k i)]

end w299695.w061498
