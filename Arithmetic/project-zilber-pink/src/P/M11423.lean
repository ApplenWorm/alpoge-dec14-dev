import P.M74890
import P.M68314

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix
open scoped Kronecker
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
theorem w349996 [Nonempty ι] (o : τ ≃ ι × κ) {T : Type} {X : T → Matrix ι ι ℂ} {Y : T → Matrix τ τ ℂ} {C : Matrix τ τ ℂ}
    (e : ∀ x, Y x = (blockDiagonal fun _ => X x).submatrix o o) (s : ∀ M, (∀ x, M * X x = X x * M) → ∃ w : ℂ, M = w • 1)
    (a : ∀ x, C * Y x = Y x * C) (b : ∀ B, B.trace = 0 → (∀ x, B * Y x = Y x * B) → C * B = B * C) (t : C.trace = 0) : C = 0 := by
  obtain ⟨C, rfl⟩ : ∃ C' : Matrix _ _ ℂ, C'.submatrix o o = C := ⟨C.submatrix o.symm o.symm, by simp⟩
  have i : ∀ {M N : Matrix (ι × κ) (ι × κ) ℂ}, M.submatrix o o = N.submatrix o o → M = N := fun h => (reindex o.symm o.symm).injective h
  have tr : ∀ M : Matrix (ι × κ) (ι × κ) ℂ, (M.submatrix o o).trace = M.trace := fun M => o.sum_comp fun j => M j j
  simp only [e, submatrix_mul_equiv] at a b
  choose w h using fun k l => s (of fun p q => C (p, k) (q, l)) fun x => Matrix.ext fun p q => by
    simpa [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun₂ (i (a x)) (p, k) (q, l)
  obtain rfl : C = 1 ⊗ₖ of w := Matrix.ext fun p q => (congrFun₂ (h p.2 q.2) p.1 q.1).trans (mul_comm _ _)
  rw [tr, trace_kronecker, trace_one, mul_eq_zero, Nat.cast_eq_zero] at t
  rw [w443571 (t.resolve_left Fintype.card_ne_zero) fun k l d => Matrix.ext fun k' l' => ?_, kronecker_zero, submatrix_zero]; · rfl
  have := b ((1 ⊗ₖ single k l 1).submatrix o o) (by rw [tr, trace_kronecker, trace_single_eq_of_ne _ _ _ d, mul_zero]) fun x => by
    simp only [submatrix_mul_equiv, ← kronecker_one, ← mul_kronecker_mul, one_mul, mul_one]
  simp only [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul] at this
  simpa [sub_eq_zero] using congrFun₂ (i this) (Classical.arbitrary ι, k') (Classical.arbitrary ι, l')
theorem w455604 {A : Matrix ι ι ℤ} {ϖ : ι → ℤ} {s : Finset (ι → ℤ)} (d : A.det ≠ 0) (t : ∀ i, A i i = 2)
    (w785338 : ∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s) (w236842 : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) {M : Matrix s s ℂ}
    (h : ∀ i, M * w842049 s i = w842049 s i * M ∧ M * (w842049 s i)ᵀ = (w842049 s i)ᵀ * M) :
    M = diagonal M.diag ∧ ∀ (m : s) i, M.diag ⟨_, w785338 m m.2 i⟩ = M.diag m := by
  have e : M = diagonal M.diag := (IsDiag.diagonal_diag fun p q n => by_contra fun z => n (Subtype.ext (sub_eq_zero.1
    (eq_zero_of_vecMul_eq_zero d (funext fun i => ?_))))).symm
  · have k : ∀ i (p q : s), q.1 = p.1 + Pi.single i 1 → M.diag p = M.diag q := fun i p q u => by
      have := congrFun₂ (h i).1 p q
      rw [e, diagonal_mul, mul_diagonal] at this
      simpa [w842049, u] using this
    refine ⟨e, fun m i => ?_⟩
    have := abs_le.1 (w236842 m m.2 i)
    obtain u | u | u : (ϖ - m.1 ᵥ* A) i = -1 ∨ (ϖ - m.1 ᵥ* A) i = 0 ∨ (ϖ - m.1 ᵥ* A) i = 1 := by omega
    exacts [k i _ _ (by simp only [u, Pi.single_neg, neg_add_cancel_right]), congrArg _ (Subtype.ext (by
      simp only [u, Pi.single_zero, add_zero])), (k i _ _ (by simp only [u])).symm]
  have : M * ⁅w842049 s i, (w842049 s i)ᵀ⁆ = ⁅w842049 s i, (w842049 s i)ᵀ⁆ * M := by
    rw [Ring.lie_def]
    linear_combination (norm := noncomm_ring) (h i).1 * (w842049 s i)ᵀ + w842049 s i * (h i).2 - (h i).2 * w842049 s i - (w842049 s i)ᵀ * (h i).1
  replace this := congrFun₂ this p q
  rw [w913999 t w785338 w236842, mul_diagonal, diagonal_mul, mul_comm, mul_left_inj' z, Int.cast_inj, Pi.sub_apply, Pi.sub_apply,
    sub_right_inj] at this
  rw [sub_vecMul, Pi.sub_apply, this, sub_self, Pi.zero_apply]
theorem w502347 {E : IntermediateField ℚ ℂ} [Nonempty κ] (o : τ ≃ ι × κ) : ∃ Φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix τ τ ℂ,
    (∀ M, Φ M = (blockDiagonal fun _ => M).submatrix o o) ∧ (∀ M, Φ M = 0 → M = 0) ∧
    (∀ d, Φ (diagonal d) = diagonal fun j => d (o j).1) ∧ ∀ M, (M.trace = 0 → (Φ M).trace = 0) ∧ Φ Mᴴ = (Φ M)ᴴ ∧
      (∀ σ : ℂ ≃+* ℂ, Φ (M.map σ) = (Φ M).map σ) ∧ ((∀ p q, M p q ∈ E) → ∀ p q, Φ M p q ∈ E) := by
  refine ⟨AlgHom.ofLinearMap ⟨⟨fun M => (blockDiagonal fun _ : κ => M).submatrix o o, fun M N => congrArg (submatrix · o o)
    (blockDiagonal_add (fun _ => M) fun _ => N)⟩, fun c M => congrArg (submatrix · o o) (blockDiagonal_smul c fun _ => M)⟩
    ((congrArg (submatrix · o o) blockDiagonal_one).trans (submatrix_one_equiv o)) fun M N =>
    (congrArg (submatrix · o o) (blockDiagonal_mul (fun _ => M) fun _ => N)).trans (submatrix_mul_equiv _ _ _ o _).symm,
    fun _ => rfl, fun M z => Matrix.ext fun p q => ?_, fun d => (congrArg (submatrix · o o) (blockDiagonal_diagonal fun _ => d)).trans
    (submatrix_diagonal_equiv _ o), fun M => ⟨fun t => (o.sum_comp fun j => blockDiagonal (fun _ : κ => M) j j).trans
    ((trace_blockDiagonal _).trans (by simp [t])), congrArg (submatrix · o o) (blockDiagonal_conjTranspose fun _ => M).symm,
    fun σ => congrArg (submatrix · o o) (blockDiagonal_map (fun _ => M) σ (map_zero σ)).symm, fun m p q => ?_⟩⟩
  · simpa using congrFun₂ (show (blockDiagonal fun _ : κ => M).submatrix o o = 0 from z)
      (o.symm (p, Classical.arbitrary κ)) (o.symm (q, Classical.arbitrary κ))
  · change ite _ _ _ ∈ E
    split_ifs; exacts [m _ _, zero_mem _]
end w581521.LT.M
