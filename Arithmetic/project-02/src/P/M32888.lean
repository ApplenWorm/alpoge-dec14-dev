module
public import P.M35996

@[expose] public section

namespace w439130.w250134

private theorem w329086 {γ : Type*} {n : ℕ} (H : Finite γ → Nat.card γ ≤ n) : Nat.card γ ≤ n := by
  rcases finite_or_infinite γ with hγ | hγ
  · exact H hγ
  · rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le n

end w439130.w250134

namespace w439130.V.w618655.w767388
variable {G f : ℕ → ℕ} (h : w767388 G) {i b x y : ℕ}
include h

theorem v558824 (i : ℕ) (hx : x ≤ b) : x ≤ G^[i] b := hx.trans (h.w016201 i b)

theorem w274797 {j : ℕ} (hx : x ≤ G^[j] (G^[i] b)) : x ≤ G^[j + i] b :=
  h.up (by rwa [Function.iterate_add_apply]) le_rfl

theorem v207317 : 1 ≤ G^[i + 1] b := by have := h.w877084 (i + 1) b; omega

theorem v764192 (hx : x ≤ 1000) : x ≤ G^[i + 2] b := h.up (hx.trans (h.w397981 b)) (by omega)

theorem v749740 (hx : x ≤ G^[i] b) : x + 1 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; have := h.w188650 (G^[i] b); omega

theorem v796781 (hx : x ≤ G^[i] b) : x - y ≤ G^[i] b := h.up ((Nat.sub_le x y).trans hx) le_rfl

theorem v812981 {α : Type*} {s : Finset α} {u : α → ℕ} (hs : s.card ≤ G^[i] b) (hu : ∀ a ∈ s, u a ≤ G^[i] b) :
    ∑ a ∈ s, u a ≤ G^[i + 1] b := by
  refine (Finset.sum_le_card_nsmul s u _ hu).trans ?_
  rw [smul_eq_mul]
  exact h.v904578 hs le_rfl

theorem v637231 {n : ℕ} (hn : n ≤ G^[i] b) : (Finset.range n).card ≤ G^[i] b := by
  rw [Finset.card_range]; exact h.up hn le_rfl

theorem w877672 {α : Type*} [Fintype α] (hα : Nat.card α ≤ G^[i] b) :
    (Finset.univ : Finset α).card ≤ G^[i] b := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h.up hα le_rfl

section Card
variable {α β : Type*}

theorem w623132 {n : ℕ} (hn : n ≤ G^[i] b) : Nat.card (Fin n) ≤ G^[i] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h.up hn le_rfl

theorem w024953 : Nat.card Unit ≤ G^[i + 1] b := by
  rw [Nat.card_unique]; exact h.v207317

theorem w986400 : Nat.card Bool ≤ G^[i + 1] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, Function.iterate_succ_apply']
  have := h.w188650 (G^[i] b); omega

theorem w311220 (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α ⊕ β) ≤ G^[i + 1] b :=
  w439130.w250134.w329086 fun _ => by
    have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective
    have : Finite β := Finite.of_injective (Sum.inr : β → α ⊕ β) Sum.inr_injective
    rw [Nat.card_sum]; exact h.v707039 hα hβ

theorem w375862 (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α × β) ≤ G^[i + 1] b := by
  rw [Nat.card_prod]; exact h.v904578 hα hβ

theorem w118296 [Finite α] (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card (α → β) ≤ G^[i + 1] b := by
  rw [Nat.card_fun]; exact h.v049081 hβ hα

theorem w968438 [Finite α] {γ : α → Type*} [∀ a, Finite (γ a)] (hα : Nat.card α ≤ G^[i] b)
    (hγ : ∀ a, Nat.card (γ a) ≤ G^[i] b) : Nat.card (Σ a, γ a) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma]; exact h.v812981 (h.w877672 hα) fun a _ => hγ a

theorem v032767 [Finite α] (p : α → Prop) (hα : Nat.card α ≤ G^[i] b) :
    Nat.card {a // p a} ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hα) le_rfl

theorem w124477 [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Set α) ≤ G^[i + 1] b := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
  exact h.w089393 hα

theorem w522212 [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Finset α) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, ← Nat.card_eq_fintype_card]
  exact h.w089393 hα

theorem v996725 [Finite β] {u : α → β} (hu : Function.Injective u) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card α ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective u hu).trans hβ) le_rfl

end Card

section Real
variable {r r' : ℝ}

theorem v227764 (hr : r ≤ (G^[i] b : ℕ)) : ⌈r⌉₊ ≤ G^[i] b := h.up (Nat.ceil_le.mpr hr) le_rfl

theorem v564028 (hx : x ≤ G^[i] b) : (x : ℝ) ≤ (G^[i] b : ℕ) := Nat.cast_le.mpr (h.up hx le_rfl)

theorem w638031 {j : ℕ} (hr : r ≤ (G^[i] b : ℕ)) (hij : i ≤ j) : r ≤ (G^[j] b : ℕ) :=
  hr.trans (Nat.cast_le.mpr (h.w324033 hij le_rfl))

theorem w181104 (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) : r + r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.v707039 (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  linarith

theorem w433981 (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) (h₀ : 0 ≤ r') :
    r * r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.v904578 (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  calc r * r' ≤ (G^[i] b : ℕ) * r' := mul_le_mul_of_nonneg_right hr h₀
    _ ≤ (G^[i] b : ℕ) * (G^[i] b : ℕ) := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
    _ ≤ _ := this

end Real

end w439130.V.w618655.w767388
