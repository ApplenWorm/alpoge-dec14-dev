module

public import P.M84136
public import P.M60539

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace w357961.v174784.w303464

variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R)
  {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem v904578 {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ} {m' : Matrix κ' ι' ℚ}
    (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ) (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k')
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : p * (m * q) = m') : r.N b' a' m' ≤ r.N b a m :=
  h ▸ (r.row b b' a' _ p hp).trans (r.col b a a' m q hq)

theorem w253818 {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ} {m' : Matrix κ' ι' ℚ}
    (f : κ' → κ) (e : ι' → ι) (hb : ∀ k, b (f k) ≤ b' k) (ha : ∀ i, a' i ≤ a (e i))
    (hm : ∀ k i, m' k i = m (f k) (e i)) : r.N b' a' m' ≤ r.N b a m := by
  refine v904578 r (w051120 ℚ f) (w051120 ℚ e)ᵀ (fun k' k h => ?_) (fun i i' h => ?_) ?_
  · obtain rfl : k = f k' := by simpa [w051120] using h
    exact hb k'
  · obtain rfl : i = e i' := by simpa [w051120] using h
    exact ha i'
  · rw [← transpose_transpose (m * _), transpose_mul, transpose_transpose, w079189, w079189]
    ext k i
    exact (hm k i).symm

theorem w989294 {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ} {m' : Matrix κ' ι' ℚ}
    (f : κ' ≃ κ) (e : ι' ≃ ι) (hb : ∀ k, b' k = b (f k)) (ha : ∀ i, a' i = a (e i))
    (hm : ∀ k i, m' k i = m (f k) (e i)) : r.N b' a' m' = r.N b a m :=
  le_antisymm (w253818 r f e (fun k => (hb k).ge) (fun i => (ha i).le) hm)
    (w253818 r f.symm e.symm (fun k => by simp [hb]) (fun i => by simp [ha]) fun k i => by simp [hm])

theorem w839742 (c : κ → R) (d : μ → R) (a : ι → C) (p : Matrix κ ι ℚ) (m : Matrix μ ι ℚ) :
    r.N c a p ≤ r.N (Sum.elim c d) a (fromRows p m) :=
  w253818 r Sum.inl id (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl

theorem w315646 {a : ι → C} {a' : ι' → C} {c : κ → R} {c' : κ' → R} (d : μ → R) {p : Matrix κ ι ℚ}
    {p' : Matrix κ' ι' ℚ} (m : Matrix μ ι' ℚ) (f : Matrix ι' ι ℚ) (g : Matrix κ' κ ℚ)
    (hf : ∀ i' i, f i' i ≠ 0 → a i ≤ a' i') (hg : ∀ k' k, g k' k ≠ 0 → c k ≤ c' k') (h : p' * f = g * p) :
    r.N (Sum.elim c d) a (fromRows p (m * f)) + r.N c' a' p' ≤
      r.N c a p + r.N (Sum.elim c' d) a' (fromRows p' m) := by
  classical
  refine (r.block _ c' a a' _ p' (fromRows 0 m)).2.trans (le_of_le_of_eq ?_ (r.block c _ a a' p _ 0).1)
  refine v904578 r (fromBlocks (fromRows 1 0) (fromBlocks 0 0 0 1) (-g) (fromCols 1 0)) (fromBlocks 1 0 f 1)
    ?_ ?_ ?_
  · rintro ((k | k) | k) (l | l | l) w794563 <;> simp [one_apply] at w794563 ⊢
    exacts [w794563 ▸ le_rfl, w794563 ▸ le_rfl, hg _ _ w794563, w794563 ▸ le_rfl]
  · rintro (i | i) (j | j) hij <;> simp [one_apply] at hij ⊢
    exacts [hij ▸ le_rfl, hf _ _ hij, hij ▸ le_rfl]
  · simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromRows_mul, Matrix.one_mul, fromCols_mul_fromRows, fromBlocks_mul_fromRows, h, Matrix.neg_mul,
      neg_add_cancel]
    ext ((k | k) | k) (l | l) <;> simp

end w357961.v174784.w303464
