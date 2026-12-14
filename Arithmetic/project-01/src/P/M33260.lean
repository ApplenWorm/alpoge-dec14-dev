module
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w793959
open Matrix Polynomial

theorem w110919 {F n : Type} [Field F] [Infinite F] [Fintype n] [DecidableEq n]
    (M₀ M₁ M₂ : Matrix n n F)
    (h : ∀ y₀ y₁ y₂ : n → F, M₀ *ᵥ y₀ = 0 → M₀ *ᵥ y₁ + M₁ *ᵥ y₀ = 0 →
      M₀ *ᵥ y₂ + M₁ *ᵥ y₁ + M₂ *ᵥ y₀ = 0 → y₀ = 0) :
    ∃ t : F, (M₀ + t • M₁ + t ^ 2 • M₂).det ≠ 0 := by
  classical
  let P : Matrix n n F[X] := M₀.map C + (X : F[X]) • M₁.map C + (X : F[X]) ^ 2 • M₂.map C
  have w107513 : ∀ i j, P i j = C (M₀ i j) + X * C (M₁ i j) + X ^ 2 * C (M₂ i j) := by
    intro i j; simp [P]
  have heval : ∀ t : F, (evalRingHom t).mapMatrix P = M₀ + t • M₁ + t ^ 2 • M₂ := by
    intro t; ext i j; simp [w107513]; ring
  by_contra w264725
  push_neg at w264725
  have w557112 : P.det = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero, ← coe_evalRingHom, RingHom.map_det, heval, w264725 t]
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
  have hex : ∃ d, (fun i => (v i).coeff d) ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply w961853
    funext i
    ext d
    simpa using congrFun (hno d) i
  set d := Nat.find hex
  have w159613 : ∀ e < d, ∀ i, (v i).coeff e = 0 := fun e he i =>
    congrFun (not_not.mp (Nat.find_min hex he)) i
  have hdvd : ∀ i, X ^ d ∣ v i := fun i => Polynomial.X_pow_dvd_iff.mpr fun e he => w159613 e he i
  choose w hw using hdvd
  have hvw : v = (X : F[X]) ^ d • w := by funext i; simp [hw i]
  have w106157 : P *ᵥ w = 0 := by
    have h1 : (X : F[X]) ^ d • (P *ᵥ w) = 0 := by rw [← mulVec_smul, ← hvw, w573381]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ X_ne_zero)
    · exact h2
  let y : ℕ → n → F := fun e i => (w i).coeff e
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply Nat.find_spec hex
    funext i
    have w806280 : (w i).coeff 0 = 0 := congrFun h0 i
    show (v i).coeff d = 0
    rw [hw i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, w806280]
  have hc : ∀ i e, ((P *ᵥ w) i).coeff e = 0 := fun i e => by simp [w106157]
  have w446696 : ∀ (a b c : F) (p : F[X]), ((C a + X ^ 1 * C b + X ^ 2 * C c) * p).coeff 0 = a * p.coeff 0 := by
    intro a b c p
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    norm_num
  have w593734 : ∀ (a b c : F) (p : F[X]), ((C a + X ^ 1 * C b + X ^ 2 * C c) * p).coeff 1 =
      a * p.coeff 1 + b * p.coeff 0 := by
    intro a b c p
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    norm_num
  have w362322 : ∀ (a b c : F) (p : F[X]), ((C a + X ^ 1 * C b + X ^ 2 * C c) * p).coeff 2 =
      a * p.coeff 2 + b * p.coeff 1 + c * p.coeff 0 := by
    intro a b c p
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    norm_num
  have w424693 : ∀ i j, P i j = C (M₀ i j) + X ^ 1 * C (M₁ i j) + X ^ 2 * C (M₂ i j) := by
    intro i j; rw [pow_one]; exact w107513 i j
  apply hy0
  apply h (y 0) (y 1) (y 2)
  · funext i
    have := hc i 0
    simp only [mulVec, dotProduct, w424693, finset_sum_coeff, w446696] at this
    simpa [mulVec, dotProduct, y] using this
  · funext i
    have := hc i 1
    simp only [mulVec, dotProduct, w424693, finset_sum_coeff, w593734, Finset.sum_add_distrib] at this
    simpa [mulVec, dotProduct, y] using this
  · funext i
    have := hc i 2
    simp only [mulVec, dotProduct, w424693, finset_sum_coeff, w362322, Finset.sum_add_distrib] at this
    simpa [mulVec, dotProduct, y] using this

def w627582 {F τ n : Type} [Field F] [Fintype n] (B : τ → Matrix n n F) :
    Submodule F (Matrix n n F) :=
  Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t})

variable {F τ n : Type} [Field F] [Fintype n] [DecidableEq n]

theorem w586081 (B : τ → Matrix n n F) :
    Submodule.span F (Set.range B) ≤ w627582 B :=
  Submodule.span_mono Set.subset_union_left

theorem w217547 (B : τ → Matrix n n F) (k : τ) (C : Matrix n n F) {A : Matrix n n F}
    (hA : A ∈ Submodule.span F (Set.range B)) : B k * C * A - A * C * B k ∈ w627582 B := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact Submodule.subset_span (Or.inr ⟨k, t, C, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    have e : B k * C * (x + y) - (x + y) * C * B k =
        (B k * C * x - x * C * B k) + (B k * C * y - y * C * B k) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [e]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : B k * C * (c • x) - (c • x) * C * B k = c • (B k * C * x - x * C * B k) := by
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem w111472 (B : τ → Matrix n n F) {P Q N : Matrix n n F} (hPQ : P * Q = 1)
    (hN : N ∈ w627582 (fun t => Pᵀ * B t * P)) : Qᵀ * N * Q ∈ w627582 B := by
  have e2 : ∀ X : Matrix n n F, Qᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, hPQ, transpose_one, Matrix.one_mul]
  induction hN using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩ | ⟨t, t', C, rfl⟩
    · refine Submodule.subset_span (Or.inl ⟨t, ?_⟩)
      simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one, e2]
    · refine Submodule.subset_span (Or.inr ⟨t, t', P * C * Pᵀ, ?_⟩)
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one, e2]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

theorem w674775 {B : τ → Matrix n n F} (hB : ∀ t, (B t).IsSymm) {A : Matrix n n F}
    (hA : A ∈ Submodule.span F (Set.range B)) : A.IsSymm := by
  induction hA using Submodule.span_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact hB t
  | zero => exact Matrix.isSymm_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

theorem w487394 [Invertible (2 : F)] {A : Matrix n n F} (hA : A.IsSymm) :
    ∃ P Q : Matrix n n F, P * Q = 1 ∧ ∃ a : n → F, Pᵀ * A * P = diagonal a := by
  have hB : (Matrix.toBilin' A).IsSymm := by
    refine LinearMap.BilinForm.isSymm_def.mpr fun x y => ?_
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  obtain ⟨v, w573381⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  let e : n ≃ Fin (Module.finrank F (n → F)) :=
    Fintype.equivFinOfCardEq (Module.finrank_fintype_fun_eq_card F).symm
  let b : Module.Basis n F (n → F) := v.reindex e.symm
  refine ⟨(Pi.basisFun F n).toMatrix b, b.toMatrix (Pi.basisFun F n),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, fun i => (Matrix.toBilin' A) (b i) (b i), ?_⟩
  have hentry : ∀ i j, (((Pi.basisFun F n).toMatrix b)ᵀ * A * (Pi.basisFun F n).toMatrix b) i j =
      Matrix.toBilin' A (b i) (b j) := by
    intro i j
    rw [Matrix.toBilin'_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  ext i j
  rw [hentry, diagonal_apply]
  split_ifs with hij
  · rw [hij]
  · have := w573381 (e.injective.ne hij)
    simpa [b, Module.Basis.reindex_apply] using this

theorem w630564 [Infinite F] (a : n → F) (M : Matrix n n F)
    (hmax : ∀ s : F, (diagonal a + s • M).rank ≤ (diagonal a).rank) {i i' : n} (hi : a i = 0)
    (hi' : a i' = 0) : M i i' = 0 := by
  classical
  by_contra hM
  let r : Option {j // a j ≠ 0} → n := fun o => o.elim i Subtype.val
  let c : Option {j // a j ≠ 0} → n := fun o => o.elim i' Subtype.val
  have w908846 : ∀ (y : Option {j // a j ≠ 0} → F) (j : {j // a j ≠ 0}),
      ((diagonal a).submatrix r c *ᵥ y) (some j) = a j * y (some j) := by
    intro y j
    have w713276 : (j : n) ≠ i' := fun h => j.2 (h ▸ hi')
    simp [mulVec, dotProduct, Fintype.sum_option, r, c, diagonal_apply, w713276, Subtype.val_inj]
  have hnone : ∀ y : Option {j // a j ≠ 0} → F, ((diagonal a).submatrix r c *ᵥ y) none = 0 := by
    intro y
    simp [mulVec, dotProduct, r, c, diagonal_apply, hi]
  obtain ⟨t, ht⟩ := w110919 ((diagonal a).submatrix r c) (M.submatrix r c) 0 (by
    intro y₀ y₁ _ h0 h1 _
    have hs : ∀ j, y₀ (some j) = 0 := fun j => by
      have := congrFun h0 (some j)
      rw [w908846] at this
      exact (mul_eq_zero.mp this).resolve_left j.2
    have hn : y₀ none = 0 := by
      have := congrFun h1 none
      simp only [Pi.add_apply, hnone, zero_add, Pi.zero_apply] at this
      simp only [mulVec, dotProduct, Fintype.sum_option, hs, mul_zero, Finset.sum_const_zero,
        add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hM
    funext o
    cases o with
    | none => exact hn
    | some j => exact hs j)
  have hsub : (diagonal a).submatrix r c + t • M.submatrix r c + t ^ 2 • (0 : Matrix _ _ F) =
      (diagonal a + t • M).submatrix r c := by
    ext; simp
  rw [hsub] at ht
  have h1 := rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  have h2 := rank_submatrix_le (diagonal a + t • M) r c
  have h3 := hmax t
  rw [rank_diagonal, h1, Fintype.card_option] at *
  omega

end w439130.w611278.w960669.w793959
