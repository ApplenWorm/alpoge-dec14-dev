module
public import P.M12131

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (k) in
def w476907 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : v921748 k F → F :=
  w636813 t (-(γ * (t ^ (i + 1))⁻¹ * w093574 k x t * (w093574 k x t ^ n)⁻¹))

theorem w344640 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : w476907 k x n t γ i ∈ w365380 k F := by
  exact w630172 t _

theorem w984170 {x t : F} (hx : w903725 k x) (ht : w903725 k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * w093574 k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    w081683 k x (h • w476907 k x n t γ i) = Q.coeff i := by
  have hD : w093574 k x t ≠ 0 := (w646193 hx).1 ht
  have w592256 : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * w093574 k x t * (w093574 k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * w093574 k x t := by
    rw [hh]
    field_simp
  rw [w476907, w636559, e, w758270 hx ht w592256, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem w468850 {x t : F} (hx : w903725 k x) (ht : w903725 k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * w093574 k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    w081683 k x (h • w476907 k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : w093574 k x t ≠ 0 := (w646193 hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have w592256 : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have w696391 : w093574 k x t ^ M * w093574 k x t ^ p = w093574 k x t ^ (p * n) * w093574 k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * w093574 k x t * (w093574 k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * w093574 k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (w093574 k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have w547519 : w093574 k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * w696391
  rw [w476907, w549348 _ _ hp, w636559, e, w758270 hx ht w592256, coeff_neg, neg_neg]

theorem w342572 {x : F} (hx : w903725 k x) {ι : Type} [Fintype ι]
    {α : ι → v921748 k F → F} (hα : ∀ l, α l ∈ w365380 k F) (c : ι → k) (h : F) :
    w081683 k x (h • ∑ l, c l • α l) = ∑ l, c l * w081683 k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ w365380 k F := fun l _ =>
    w097832 ((w365380 k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [w283468 hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => w115373 hx ((w365380 k F).smul_mem h (hα l)) (c l)

theorem w471576 {x : F} (hx : w903725 k x) {ι : Type} [Fintype ι]
    {α : ι → v921748 k F → F} (hα : ∀ l, α l ∈ w365380 k F) (c : ι → k) (h : F) :
    w081683 k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * w081683 k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact w342572 hx (fun l => w975785 (hα l) p) _ h

end w439130.w250134
