import Mathlib

set_option autoImplicit false
namespace w675311.v011509
open MvPolynomial Matrix Module
section
variable {k m n : Type} [Field k] [Fintype m] [Fintype n] (M : Matrix m n k) {r : ℕ}
theorem w581994 (h : M.rank = r) : ∃ ι : Fin r → m, LinearIndependent k (M.submatrix ι id).row := by
  subst h
  rw [rank_eq_finrank_span_row]
  obtain ⟨f, a, -, c⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range M.row)
  choose ι e using a
  obtain rfl : (fun i => M.row (ι i)) = f := funext e
  exact ⟨ι, c⟩
theorem w552734 (h : M.rank = r) : ∃ (ι : Fin r → m) (κ : Fin r → n), (M.submatrix ι κ).det ≠ 0 := by
  obtain ⟨ι, a⟩ := w581994 M h
  obtain ⟨κ, b⟩ := w581994 (M.submatrix ι id)ᵀ (r := r) (by rw [rank_transpose, a.rank_matrix, Fintype.card_fin])
  refine ⟨ι, κ, ?_⟩
  have := (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 b)
  rw [← det_transpose]
  exact this.ne_zero
theorem w005333 (h : M.rank = r) (ι : Fin (r + 1) → m) (κ : Fin (r + 1) → n) : (M.submatrix ι κ).det = 0 := by
  by_contra z
  have := rank_submatrix_le M ι κ
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit z)), Fintype.card_fin] at this
  omega
omit [Fintype m] in
theorem v857391 {w : Fin r → n → k} (li : LinearIndependent k w) (e : ∀ v, v ∈ Submodule.span k (Set.range w) ↔ M *ᵥ v = 0) : M.rank + r = Fintype.card n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [show LinearMap.ker M.mulVecLin = Submodule.span k (Set.range w) from Submodule.ext fun v => (e v).symm, finrank_span_eq_card li,
    Fintype.card_fin, finrank_fintype_fun_eq_card] at this
  exact this
end
variable {σ A : Type} [CommRing A]
theorem v926915 (q : MvPolynomial σ A) {g : MvPolynomial σ A} {d : ℕ} (hg : g.IsHomogeneous d) (k : ℕ) :
    homogeneousComponent k (q * g) = (if d ≤ k then homogeneousComponent (k - d) q else 0) * g := by
  induction q using MvPolynomial.induction_on' with
  | add p q a b =>
    rw [add_mul, map_add, a, b, map_add]
    split_ifs <;> simp [add_mul]
  | monomial u c =>
    have h := isHomogeneous_monomial c (rfl : u.degree = _)
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (h.mul hg)), homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 h)]
    split_ifs <;> first | rfl | omega | simp
theorem w287063 {c e : ℕ} (M : Matrix (Fin c) (Fin c) (MvPolynomial σ A)) (h : ∀ i j, (M i j).IsHomogeneous e) : M.det.IsHomogeneous (c * e) := by
  rw [det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  have := IsHomogeneous.prod Finset.univ (fun i => M (s i) i) (fun _ => e) fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [← map_intCast (C : A →+* MvPolynomial σ A)]
  exact this.C_mul _
end w675311.v011509
