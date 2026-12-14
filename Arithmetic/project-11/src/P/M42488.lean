module

public import P.M56010

@[expose] public section

open Matrix
noncomputable section
namespace w357961.w573529

structure w911336 (R T : Type) [CommRing R] [Preorder T] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (ι → T) → Matrix κ ι R → ℝ
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (a : ι → T), N a (0 : Matrix κ ι R) = 0
  row : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → T) (s : Matrix μ κ R) (t : Matrix κ ι R),
    N a (s * t) ≤ N a t
  col : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (b : κ → T) (a : ι → T) (s : Matrix μ κ R)
    (t : Matrix κ ι R), w216235 b a t → N a (s * t) ≤ N b s
  diag : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : ι → T) (a' : ι' → T)
    (t : Matrix κ ι R) (t' : Matrix κ' ι' R), N (Sum.elim a a') (fromBlocks t 0 0 t') ≤ N a t + N a' t'
  w881442 : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : ι → T) (a' : ι' → T)
    (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    N a t + N a' t' ≤ N (Sum.elim a a') (fromBlocks t w 0 t')

namespace w911336
variable {R T : Type} [CommRing R] [Preorder T] (r : w911336 R T) {ι κ ν ν' μ μ' : Type} [Fintype ι] [Fintype κ]
  [Fintype ν] [Fintype ν'] [Fintype μ] [Fintype μ']

theorem w571914 (a : ν → T) {t : Matrix κ ν R} {t' : Matrix μ ν R} (s : Matrix μ κ R) (h : s * t = t') :
    r.N a t' ≤ r.N a t := h ▸ r.row a s t

theorem v470245 (a : ν → T) (p : Matrix ι ν R) : r.N a (fromRows (0 : Matrix μ ν R) p) = r.N a p := by
  classical
  refine le_antisymm (r.w571914 a (fromRows 0 1) ?_) (r.w571914 a (fromCols 0 1) ?_)
  · simp [fromRows_mul]
  · simp [fromCols_mul_fromRows]

theorem w239179 (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    r.N a (fromRows (fromRows k (t * p)) p) = r.N a (fromRows k p) := by
  classical
  refine le_antisymm (r.w571914 a (fromRows (fromBlocks 1 0 0 t) (fromCols 0 1)) ?_)
    (r.w571914 a (fromBlocks (fromCols 1 0) 0 0 1) ?_)
  · simp [fromRows_mul, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  · simp [fromBlocks_mul_fromRows, fromCols_mul_fromRows]

theorem w315646 {a : ν → T} {a' : ν' → T} {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {p : Matrix ι ν R}
    {p' : Matrix ι ν' R} {θ : Matrix ν' ν R} (hθ : w216235 a' a θ) {l : Matrix μ' μ R} {l' : Matrix ι μ R}
    (hk : k' * θ = l * k) (hp : p' * θ = p + l' * k) :
    r.N a (fromRows k p) - r.N a k ≤ r.N a' (fromRows k' p') - r.N a' k' := by
  classical
  have hcol : w216235 (Sum.elim a a') (Sum.elim a a') (fromBlocks 1 0 θ 1) := by
    rintro (i | i) (j | j) hij <;> simp [one_apply] at hij ⊢
    exacts [hij.1 ▸ le_rfl, hθ _ _ hij, hij.1 ▸ le_rfl]
  have h₁ := r.w881442 a a' (fromRows k p) k' (fromRows 0 p')
  have h₂ := r.diag a a' k (fromRows k' p')
  have h₃ := r.col _ _ (fromBlocks k 0 0 (fromRows k' p')) _ hcol
  have h₄ : r.N (Sum.elim a a') (fromBlocks (fromRows k p) (fromRows 0 p') 0 k') ≤
      r.N (Sum.elim a a') ((fromBlocks k 0 0 (fromRows k' p') : Matrix (μ ⊕ μ' ⊕ ι) (ν ⊕ ν') R) *
        (fromBlocks 1 0 θ 1 : Matrix (ν ⊕ ν') (ν ⊕ ν') R)) := by
    refine r.w571914 _ (fromBlocks (fromRows 1 (-l')) (fromBlocks 0 0 0 1) (-l) (fromCols 1 0)) ?_
    simp only [fromBlocks_multiply,  Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromRows_mul, Matrix.one_mul, fromCols_mul_fromRows, fromBlocks_mul_fromRows, hk, hp, Matrix.neg_mul,
      neg_add_cancel]
    ext ((m | m) | m) (j | j) <;> simp
  linarith

end w911336
end w357961.w573529
