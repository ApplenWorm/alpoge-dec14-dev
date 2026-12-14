module
public import P.M03559

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w495863

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

section w334822

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem w724173 (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (y : Y) :
    (Finset.univ.filter fun x => π x = y).card = (Finset.univ.filter fun x => π x = 0).card := by
  symm
  refine Finset.card_bij' (fun x _ => T y x) (fun x _ => T (-y) x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, zero_add]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, add_neg_cancel]
  · intro x _
    exact hT y x
  · intro x _
    have h := hT (-y) x
    rwa [neg_neg] at h

theorem w834921 (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) :
    Fintype.card X = Fintype.card Y * (Finset.univ.filter fun x => π x = 0).card := by
  rw [← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (by intro x _; simp),
    Finset.sum_congr rfl (fun y _ => w724173 π T hπ hT y), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

theorem w673567 (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (S : Finset Y) :
    (Finset.univ.filter fun x => π x ∈ S).card =
      S.card * (Finset.univ.filter fun x => π x = 0).card := by
  have h : ∀ y ∈ S, ((Finset.univ.filter fun x => π x ∈ S).filter fun x => π x = y).card =
      (Finset.univ.filter fun x => π x = 0).card := by
    intro y hy
    rw [← w724173 π T hπ hT y, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hy, h⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S) (by intro x hx; simpa using hx),
    Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

end w334822

def w753864 {G : Type} {κ m N N₁ : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (q : w049437 G κ m → ℕ) (α : w049437 G κ m)
    (p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) : ZMod N × ZMod N₁ :=
  ((p.2.1 α.1.1).2 (α.1.2, α.2), p.2.2 α)

def w803438 {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (q : w049437 G κ m → ℕ)
    (α : w049437 G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) :
    (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁) :=
  (p.1, fun h => ((p.2.1 h).1, (p.2.1 h).2 +
      if h = α.1.1 then (Pi.single (α.1.2, α.2) y.1 : w536022 κ m → ZMod N) else 0),
    p.2.2 + (Pi.single α y.2 : w049437 G κ m → ZMod N₁))

theorem w506768 {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (w536022 κ m → ℤ))
    (q : w049437 G κ m → ℕ) (α : w049437 G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) :
    w753864 𝓔 q α (w803438 𝓔 q α y p) = w753864 𝓔 q α p + y := by
  rcases y with ⟨t, s⟩
  simp [w753864, w803438]

theorem w707707 {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (w536022 κ m → ℤ))
    (q : w049437 G κ m → ℕ) (α : w049437 G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) :
    w803438 𝓔 q α (-y) (w803438 𝓔 q α y p) = p := by
  rcases y with ⟨t, s⟩
  rcases p with ⟨Z, γ, D⟩
  simp only [w803438, Prod.fst_neg, Prod.snd_neg]
  refine Prod.ext rfl (Prod.ext (funext fun h => ?_) ?_)
  · by_cases hh : h = α.1.1
    · subst hh
      simp [Pi.single_neg]
    · simp [hh]
  · simp [Pi.single_neg]

theorem w501451 {N N₁ : ℕ} [NeZero N] [NeZero N₁] :
    (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card ≤ N₁ * N₁ := by
  calc (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card
      ≤ ((Finset.univ : Finset (ZMod N₁)) ×ˢ Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y.2, N - 1 - y.1.val)) ?_ ?_
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hy
          have h2 := ZMod.val_lt y.2
          simp only [Finset.coe_product, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_range, Set.mem_prod, Set.mem_univ, Finset.coe_range, Set.mem_Iio]
          omega
        · intro w223984 _ y2 _ h
          simp only [Prod.mk.injEq] at h
          have h1 := ZMod.val_lt w223984.1
          have h2 := ZMod.val_lt y2.1
          exact Prod.ext (ZMod.val_injective N (by omega)) h.1
    _ = N₁ * N₁ := by simp [ZMod.card]

theorem w421152 {G : Type} {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] (𝓔 : Finset (w536022 κ m → ℤ))
    {q : w049437 G κ m → ℕ} (Z : ∀ α : w049437 G κ m, ZMod (q α)) (γ : G → w799124 𝓔 N) (D : w049437 G κ m → ZMod N₁)
    (h : ∀ α : w049437 G κ m, ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val < N) :
    w690536 𝓔 N (w961946 (q := fun _ => N₁) Z D) γ = w690536 𝓔 N Z (w466676 𝓔 N N₁ γ D) := by
  funext α
  have w573381 : ((γ α.1.1).2 (α.1.2, α.2) + (((D α).val : ℕ) : ZMod N)).val =
      ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val := by
    rw [ZMod.val_add, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show (D α).val < N by have := h α; omega), Nat.mod_eq_of_lt (h α)]
  simp only [w690536, w466676, v173046.w177996, w961946, w137588, w877402, Prod.mk.eta]
  rw [w573381]
  push_cast
  ring

theorem w084408 {G : Type} [Fintype G] [DecidableEq G] {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁]
    (𝓔 : Finset (w536022 κ m → ℤ)) (q : w049437 G κ m → ℕ) [∀ α, NeZero (q α)] {τ : ℝ}
    (hτ : ((Fintype.card (w049437 G κ m) * N₁ : ℕ) : ℝ) ≤ τ * N) :
    ((Finset.univ.filter fun p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁) =>
        w690536 𝓔 N (w961946 (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          w690536 𝓔 N p.1 (w466676 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (∀ α : w049437 G κ m, ZMod (q α)) * Fintype.card (G → w799124 𝓔 N) *
        Fintype.card (w049437 G κ m → ZMod N₁)) := by
  letI : DecidableEq ((∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) :=
    Classical.decEq _
  set S : Finset (ZMod N × ZMod N₁) := Finset.univ.filter fun y => N ≤ y.1.val + y.2.val with hS
  have hsub : (Finset.univ.filter fun p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) ×
        (w049437 G κ m → ZMod N₁) =>
        w690536 𝓔 N (w961946 (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          w690536 𝓔 N p.1 (w466676 𝓔 N N₁ p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun α : w049437 G κ m => Finset.univ.filter fun p => w753864 𝓔 q α p ∈ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra w713276
    push_neg at w713276
    apply hp
    apply w421152
    intro α
    have h := w713276 α
    simpa [hS, w753864] using h
  have hY : Fintype.card (ZMod N × ZMod N₁) = N * N₁ := by simp [ZMod.card]
  have hF : ∀ α : w049437 G κ m, (Finset.univ.filter fun p => w753864 𝓔 q α p ∈ S).card * N ≤
      N₁ * Fintype.card ((∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) := by
    intro α
    have h1 := w673567 (w753864 (N := N) (N₁ := N₁) 𝓔 q α) (w803438 𝓔 q α)
      (w506768 𝓔 q α) (w707707 𝓔 q α) S
    have h2 := w834921 (w753864 (N := N) (N₁ := N₁) 𝓔 q α) (w803438 𝓔 q α)
      (w506768 𝓔 q α) (w707707 𝓔 q α)
    have h3 : S.card ≤ N₁ * N₁ := w501451
    rw [hY] at h2
    rw [h1, h2]
    set F := (Finset.univ.filter fun p => w753864 (N := N) (N₁ := N₁) 𝓔 q α p = 0).card
    calc S.card * F * N ≤ N₁ * N₁ * F * N := by gcongr
      _ = N₁ * (N * N₁ * F) := by ring
  have hU := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun α : w049437 G κ m => Finset.univ.filter fun p => w753864 𝓔 q α p ∈ S)
  have hsum : (∑ α : w049437 G κ m, (Finset.univ.filter fun p => w753864 𝓔 q α p ∈ S).card) * N ≤
      Fintype.card (w049437 G κ m) * (N₁ * Fintype.card ((∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) ×
        (w049437 G κ m → ZMod N₁))) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _α : w049437 G κ m, N₁ * Fintype.card ((∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) ×
          (w049437 G κ m → ZMod N₁)) := Finset.sum_le_sum fun α _ => hF α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hb := (Nat.mul_le_mul_right N ((Finset.card_le_card hsub).trans hU)).trans hsum
  have hX : (Fintype.card ((∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁)) : ℝ) =
      Fintype.card (∀ α : w049437 G κ m, ZMod (q α)) * Fintype.card (G → w799124 𝓔 N) *
        Fintype.card (w049437 G κ m → ZMod N₁) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  rw [← hX]
  have hR : ((Finset.univ.filter fun p : (∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) ×
        (w049437 G κ m → ZMod N₁) =>
        w690536 𝓔 N (w961946 (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          w690536 𝓔 N p.1 (w466676 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) * N ≤
      (Fintype.card (w049437 G κ m) : ℝ) * (N₁ * Fintype.card ((∀ α : w049437 G κ m, ZMod (q α)) ×
        (G → w799124 𝓔 N) × (w049437 G κ m → ZMod N₁))) := by
    exact_mod_cast hb
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcx : (0 : ℝ) ≤ Fintype.card ((∀ α : w049437 G κ m, ZMod (q α)) × (G → w799124 𝓔 N) ×
      (w049437 G κ m → ZMod N₁)) := Nat.cast_nonneg _
  push_cast at hτ
  have w040810 := mul_le_mul_of_nonneg_right hτ hcx
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end w495863

end w920300.v193216
