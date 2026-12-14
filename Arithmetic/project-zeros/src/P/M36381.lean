module
public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w684470 {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          have hx' : n ≤ x.val + v := by simpa using hx
          have hlt := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, hlt⟩
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem w639204 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (α : σ) (T : Finset (ZMod (q α))) :
    ((Finset.univ.filter fun d : ∀ β, ZMod (q β) => d α ∈ T).card : ℝ) * q α =
      T.card * Fintype.card (∀ β, ZMod (q β)) := by
  let e := Equiv.piSplitAt α (fun β => ZMod (q β))
  have h1 : (Finset.univ.filter fun d : ∀ β, ZMod (q β) => d α ∈ T).card =
      (T ×ˢ (Finset.univ : Finset (∀ β : {j // j ≠ α}, ZMod (q β)))).card := by
    apply Finset.card_equiv e
    intro d
    simp [e, Equiv.piSplitAt_apply]
  have h2 : Fintype.card (∀ β, ZMod (q β)) =
      q α * Fintype.card (∀ β : {j // j ≠ α}, ZMod (q β)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  rw [h1, Finset.card_product, Finset.card_univ, h2]
  push_cast
  ring

theorem w858123 {Q q p : ℕ} [NeZero q] (a : ZMod Q) (d : ZMod q) (c : ZMod p)
    (h : d.val + c.val < q) :
    a + (c.val : ZMod Q) + (d.val : ZMod Q) = a + ((d + (c.val : ZMod q)).val : ZMod Q) := by
  have hc : c.val % q = c.val := Nat.mod_eq_of_lt (by omega)
  have w573381 : (d + (c.val : ZMod q)).val = d.val + c.val := by
    rw [ZMod.val_add, ZMod.val_natCast, hc, Nat.mod_eq_of_lt h]
  rw [w573381]
  push_cast
  ring

theorem w423996 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        w961946 (w961946 t.1 t.2.2) t.2.1 ≠ w961946 t.1 (w961946 t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  let B : σ → Finset ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) := fun α =>
    Finset.univ.filter fun t => q α ≤ (t.2.1 α).val + (t.2.2 α).val
  have hsub : (Finset.univ.filter
        fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
          w961946 (w961946 t.1 t.2.2) t.2.1 ≠ w961946 t.1 (w961946 t.2.1 t.2.2)) ⊆
        Finset.univ.biUnion B := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_filter]
    by_contra w713276
    push Not at w713276
    apply ht
    funext α
    exact w858123 _ _ _ (w713276 α)
  have hB : ∀ α, ((B α).card : ℝ) * q α ≤ p α * (Fintype.card (∀ α, ZMod (Q α)) *
      Fintype.card (∀ α, ZMod (q α)) * Fintype.card (∀ α, ZMod (p α))) := by
    intro α
    have e1 : B α = Finset.univ ×ˢ (Finset.univ.filter
        fun u : (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) => q α ≤ (u.1 α).val + (u.2 α).val) := by
      ext t
      simp [B]
    have e2 : ((Finset.univ.filter fun u : (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (u.1 α).val + (u.2 α).val).card : ℝ) =
        ∑ c : ∀ α, ZMod (p α), ((Finset.univ.filter fun d : ∀ α, ZMod (q α) =>
          d α ∈ Finset.univ.filter fun x : ZMod (q α) => q α ≤ x.val + (c α).val).card : ℝ) := by
      simp only [Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and]
      push_cast
      rw [Fintype.sum_prod_type_right]
    have w694113 : ∀ c : ∀ α, ZMod (p α), ((Finset.univ.filter fun d : ∀ α, ZMod (q α) =>
        d α ∈ Finset.univ.filter fun x : ZMod (q α) => q α ≤ x.val + (c α).val).card : ℝ) * q α ≤
        p α * Fintype.card (∀ α, ZMod (q α)) := by
      intro c
      rw [w639204]
      gcongr
      have h1 := w684470 (n := q α) (c α).val
      have h2 : (c α).val < p α := ZMod.val_lt _
      exact_mod_cast h1.trans h2.le
    rw [e1, Finset.card_product, Finset.card_univ]
    push_cast
    rw [mul_assoc, e2, Finset.sum_mul]
    calc _ ≤ (Fintype.card (∀ α, ZMod (Q α)) : ℝ) * ∑ c : ∀ α, ZMod (p α),
          (p α * Fintype.card (∀ α, ZMod (q α)) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun c _ => w694113 c
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  calc _ ≤ ((Finset.univ.biUnion B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((B α).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card (∀ α, ZMod (Q α)) *
          Fintype.card (∀ α, ZMod (q α)) * Fintype.card (∀ α, ZMod (p α))) := by
        gcongr with α
        have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hq]
        exact hB α
    _ = _ := by rw [Finset.sum_mul]

end w920300.v468098.w211720
