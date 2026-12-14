module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section

namespace w920300.v468098.w418820

theorem w037577 (n v : ℕ) [NeZero n] :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val) (fun x hx => ?_) ?_
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt x⟩
        · intro x _ y _ hxy
          exact ZMod.val_injective n hxy
    _ ≤ v := by simp only [Nat.card_Ico]; omega

theorem w372724 {σ Γ Δ₁ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [Fintype Δ₁]
    (a b : σ → ℕ) [∀ i, NeZero (a i)] [∀ i, NeZero (b i)] (i : σ) :
    (Finset.univ.filter fun p : Γ × (Δ₁ × (∀ j, ZMod (a j))) × (∀ j, ZMod (b j)) =>
        a i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card * a i ≤
      b i * Fintype.card (Γ × (Δ₁ × (∀ j, ZMod (a j))) × (∀ j, ZMod (b j))) := by
  classical
  let S := Equiv.piSplitAt i fun j => ZMod (a j)
  let Y := Γ × (Δ₁ × (∀ j : {j // j ≠ i}, ZMod (a j))) × (∀ j, ZMod (b j))
  let e : (Γ × (Δ₁ × (∀ j, ZMod (a j))) × (∀ j, ZMod (b j))) ≃ ZMod (a i) × Y :=
    { toFun := fun p => ((S p.2.1.2).1, (p.1, (p.2.1.1, (S p.2.1.2).2), p.2.2))
      invFun := fun z => (z.2.1, (z.2.2.1.1, S.symm (z.1, z.2.2.1.2)), z.2.2.2)
      left_inv := fun p => by simp
      right_inv := fun z => by simp }
  have hcard : Fintype.card (Γ × (Δ₁ × (∀ j, ZMod (a j))) × (∀ j, ZMod (b j))) =
      a i * Fintype.card Y := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  have hbij : (Finset.univ.filter fun p : Γ × (Δ₁ × (∀ j, ZMod (a j))) × (∀ j, ZMod (b j)) =>
        a i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card =
      (Finset.univ.filter fun z : ZMod (a i) × Y => a i ≤ z.1.val + (z.2.2.2 i).val).card := by
    refine Finset.card_bij (fun p _ => e p) (fun p hp => ?_) (fun p _ p' _ h => e.injective h)
      (fun z hz => ⟨e.symm z, ?_, e.apply_symm_apply z⟩)
    · simpa [e, S] using hp
    · have : e (e.symm z) = z := e.apply_symm_apply z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [← this] at hz
      simpa [e, S] using hz
  have hsum : (Finset.univ.filter fun z : ZMod (a i) × Y => a i ≤ z.1.val + (z.2.2.2 i).val).card ≤
      b i * Fintype.card Y := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    calc ∑ y : Y, ∑ x : ZMod (a i), (if a i ≤ x.val + (y.2.2 i).val then 1 else 0)
        ≤ ∑ _y : Y, b i := Finset.sum_le_sum fun y _ => by
          rw [← Finset.card_filter]
          exact (w037577 (a i) _).trans (ZMod.val_lt _).le
      _ = b i * Fintype.card Y := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hbij, hcard]
  calc _ ≤ b i * Fintype.card Y * a i := Nat.mul_le_mul_right _ hsum
    _ = _ := by rw [mul_assoc, mul_comm (Fintype.card Y)]

theorem w334052 {n₁ N : ℕ} [NeZero n₁] (x : ZMod n₁) (v : ℕ) (h : x.val + v < n₁) :
    (((x + (v : ZMod n₁)).val : ℕ) : ZMod N) = (x.val : ZMod N) + (v : ZMod N) := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : v < n₁), Nat.mod_eq_of_lt h]
  push_cast
  rfl

end w920300.v468098.w418820
