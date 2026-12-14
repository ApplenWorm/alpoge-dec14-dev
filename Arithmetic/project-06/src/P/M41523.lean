module
public import P.M31688

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w331714 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem w375574 {x : F} (hx : w903725 k x) (c : k) (b : v921748 k k⟮x⟯) :
    letI := w610369 (k := k) hx;
    -1 ≤ b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := w610369 (k := k) hx
  obtain ⟨e, -, he⟩ := w522970 (w331714 (k := k) x)
  rw [← w042603, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : w903725 k x)
include hx

theorem w660123 (h : F) :
    letI := w610369 (k := k) hx
    haveI : Nonempty (v921748 k k⟮x⟯) := inferInstance
    ∀ b : v921748 k k⟮x⟯, ∑ᶠ (Q : v921748 k F) (_ : (w334683 x).v163401 Q = b), v711957 k x Q h =
      v711957 k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := w610369 (k := k) hx
  intro b
  have hg := w012463 hx
  set ξ := AdjoinSimple.gen k x with w705032
  have w326448 : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have w218222 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← w326448, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have w713276 : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.v121985 w = 1 :=
      le_antisymm (w375574 hx _ b).2 ((b.v456744 w713276).2 (b.w350113 hle))
    have hwK : w903725 k w := (w646193 hg).2 (by
      rw [hw, map_sub, w853243 hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have w413557 : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, w326448]
      rfl
    have w631577 : w903725 k (w : F) := (w646193 hx).2 (by
      rw [w413557, map_sub, w853243 hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have w635076 : w093574 k w ξ = 1 := by
      rw [← w853243 hwK, hw, map_sub (w093574 k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have w506766 : w093574 k (w : F) x = 1 := by
      rw [← w853243 w631577, w413557, map_sub (w093574 k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [w373720 hwK hg, w635076, mul_one,
      ← w911249 hx w hwK w631577 b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [w373720 w631577 hx, w506766, mul_one]
  ·
    have hi : w903725 k ξ⁻¹ := (w646193 hg).2 (by
      rw [Derivation.leibniz_inv, w853243 hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero w218222))
    have hx0 : x ≠ 0 := fun e => w218222 (Subtype.ext (w326448.trans e))
    have w966920 : w903725 k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, w326448]
      exact (w646193 hx).2 (by
        rw [Derivation.leibniz_inv, w853243 hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have w635076 : w093574 k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (w093574 k ξ⁻¹).leibniz_inv ξ
      rw [w853243 hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * w093574 k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (w093574 k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ w218222, mul_pow, mul_assoc, e',
        mul_neg_one]
    have w506766 : w093574 k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (w093574 k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, w326448], w853243 w966920,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * w093574 k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, w326448] at e'
      rw [← one_mul (w093574 k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, w326448, e', mul_neg_one]
    have w472461 : b.v121985 ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.w866371 ξ).1 h0)
    have w065186 : b.v121985 ξ = -1 := by
      have := (w375574 hx 0 b).1
      rw [map_zero, sub_zero, ← w705032] at this
      omega
    have hb1 : b.v121985 ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, v921748.w674486, w065186]
      norm_num
    have key := w911249 hx ξ⁻¹ hi w966920 b hb1 (h * -x ^ 2)
    rw [w373720 hi hg, w635076]
    have w592256 : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← w592256, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [w373720 w966920 hx, w506766]

end w655421
