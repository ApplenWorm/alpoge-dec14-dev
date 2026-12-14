import P.M61363
import P.M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w439481

open w782822 Matrix

variable {N n : ℕ}

private theorem w645529 {C : Cone N n} {y : v506607 N} {k : ℕ} {W : Fin k → v506607 N} (u : Fin k → ℂ)
    (hW : ∀ a, C.v864413 y (W a)) : C.v864413 y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem w490105 (ξ : v506607 N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → v506607 N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ w482464 U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [w482464, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem w722332 {k : ℕ} (v : v506607 k) : (star v ⬝ᵥ v).re = w142498 v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, w142498]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem w722779 {y : v506607 N} {B : Fin n → v506607 N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → v506607 N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → v506607 N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have w573381 : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU w573381
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem w733099 (w740395 : w889430) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.w250652 δ φ e σ c) {T : ℝ} {X : ℂ → v506607 N}
    {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.w369756 T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (w364656 σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (Fin.cons (X z) (w482464 U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.v489398 δ φ (X z) (w482464 U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ v376252 (Fin.cons (X z) (w482464 U B z) : Fin (n + 1) → v506607 N) := by
  intro h1 _ w557112 w959747
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (Fin.cons (X z) (w482464 U B z)) := by
    intro z hz
    obtain ⟨⟨w557215, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨w557215, fun a => ?_, w722779 hind (w557112 z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, w482464]
      exact w645529 _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have w100591 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨w557215, htan, hind⟩, w637352⟩ := hX.1 z w100591
  obtain ⟨w206294, -, -, w632393⟩ := hc.2 (X z) w557215 (h1 z hz)
  apply w632393 _ (hframe z w100591)
  intro ξ hξ
  have w477261 := ((w740395 N n C.toCone).2.2 (X z) w557215).2.2.1 _ ⟨w557215, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (v812463 σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (w477261 _ (w206294 i))
    have w977443 : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, w637352, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, v812463, Matrix.of_apply, w977443]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      v812463 σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have w899863 : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      w177019 c (X z) := by
    ext i j
    simp [w177019, h1 z hz]
  have hH : Matrix.of (w364656 σ c L X z) =
      (v812463 σ L X z).conjTranspose * w177019 c (X z) * v812463 σ L X z := by
    ext a b
    rfl
  have key : w142498 (fun j => ξ ⬝ᵥ w482464 U B z j) = w142498 (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact w490105 ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, w899863, key, w098123, ← w722332, e1, e2, w959747 z hz, hH]


end w439130.w772194.w439481
