import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w236762 (w512847 : w660009) {y : F} (hy : y ≠ 0) (P : w877358 k F) :
    w838224 k y P = max 0 (-(P.v121985 y)) := by
  unfold w838224
  refine v211053.w436091 _ ((w512847 k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [w030724 k F] in
private theorem w730717 {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem w770783 : w753123 := by
  intro hN hI hF hS hM _ _ _ w512847 _ k F _ _ _ _ x hx
  obtain ⟨w592256, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : v211053 k F := ∑ i, w838224 k (u i : F)
  have w095606 : ∀ (P : w877358 k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.v121985 (u i))) ≤ C P := by
    intro P i
    rw [← w236762 w512847 (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => w838224 k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [w236762 w512847 (hu0 i') P]
    exact le_max_left _ _
  have w819175 : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [w236762 w512847 (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (w095606 P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.v957260, fun r => ?_⟩
  set A := (r : ℤ) • w838224 k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ w169090 k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.v182947 hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [w236762 w512847 hx0 P]
    have hc := w095606 P i
    have hui := le_max_right 0 (-(P.v121985 (u i)))
    rcases le_total 0 (P.v121985 x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := w169090 k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have w462571 : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (w730717 w592256).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have w728137 := linearIndependent_smul w462571 u.linearIndependent
  have w573381 : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert w728137 using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := w573381.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have w424931 := hS k F A (A + C) (le_add_of_nonneg_right w819175)
  rw [add_sub_cancel_left] at w424931
  have w439582 : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at w439582
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end w439130.w902588
