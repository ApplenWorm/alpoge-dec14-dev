import P.M22764

noncomputable section

open Metric
open scoped ComplexOrder

namespace w439130.w772194.v795747.w579549

open w439130.w772194.v795747.w834107 w439130.w772194.v795747.w991441

variable {N n : ℕ}

theorem w527817 (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → v506607 C.R) (y : v506607 N)
    (z : ℂ) : C.v157218 y (w291105 U c z) =
      Fin.cons (C.v157218 y (c z) 0) fun j => ∑ a, U z j a • C.v157218 y (c z) a.succ := by
  unfold Pair.v157218
  congr 1
  funext j
  simp only [w291105, w737334, Fin.cons_succ]

theorem w026068 {C : Pair N n} {T : ℝ} {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (w557112 : (Matrix.of (U z)).det ≠ 0) : C.v359387 (X z) (w291105 U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [w527817, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have w713276 : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [w713276, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero w557112 hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem w294363 {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → v506607 C.R) (z : ℂ)
    (y : v506607 N) (ξ : v506607 C.P) : (fun j => ξ ⬝ᵥ v279246 C.value y (w291105 U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ v279246 C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ v279246 C.value y (c z a))
  simp only [w291105, w737334, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem w565338 (hPL : w245994) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.w250652 δ φ h) {T : ℝ}
    {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (w557112 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (w959747 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (w364656 C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (X z) (w291105 U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.v489398 δ φ (X z) (v279246 C.field (X z) (w291105 U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ v376252 (C.v157218 (X z) (w291105 U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (X z) (w291105 U c z) := fun z hz =>
    w026068 hX hz (w557112 z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (w291105 U c z) (hbasis z hz') fun ξ hξ => ?_
  have w632393 : w782822.w177019 h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [w782822.w177019, hn1, Complex.ofReal_one, div_one]
  rw [w294363, w347061, w959747 z hz, ← w632393, w502214 hPL hX hz' hξ]
  exact w337009 _ _ _

end w439130.w772194.v795747.w579549
