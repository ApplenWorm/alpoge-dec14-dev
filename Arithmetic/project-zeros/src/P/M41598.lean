module
public import P.M15920
public import P.M45721
public import P.M31066

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w719335
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086.w540589

section w938593
variable {q m : ℕ} [NeZero q] [NeZero m]

def v815809 (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then w152302 p.1 else p.2

theorem w411292 (c : ZMod q) :
    Fintype.card {p // v815809 (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if v815809 (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [v815809, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (w152302 s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (w969994 hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), w152302 s ≠ c := by
          rintro s rfl; exact hc (by rw [w159974]; exact w622487 s)
        have w713276 : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, w713276]
    · simp only [v815809, h, ite_false]
      by_cases hyc : y = c
      · subst hyc
        simp only [h, ite_false, ite_true, zero_add]
        simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp [hyc]
  rw [Finset.sum_congr rfl fun y _ => hT y, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : c.val < q / m * m
  · simp only [hc, ite_true, Finset.sum_boole, Nat.cast_id, add_zero]
    have hl : (Finset.univ.filter fun y : ZMod q => y.val < q / m * m).card = q / m * m := by
      rw [← Fintype.card_subtype]; exact w291280
    simpa using hl
  · simp [hc]

def w914553 {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => v815809 (p.1 j, p.2 j)

theorem w955608 {D : Type} [Fintype D] [DecidableEq D] : v527728 (w914553 (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // w914553 (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // v815809 r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, w411292, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end w938593

theorem w782113 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : w778835 D q) : w909024 b a (w136914 b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [w909024, w883580.Field.w136914, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end w920300.w541013.w719335

end
