module
public import P.M66245
public import P.M27337

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open w439130.V.w972680
open Fintype (card)

private theorem w507320 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem w483115 (X : v386368) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    w572544 X ξ π o i = X.T i ∨ ∃ b j, w572544 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [w572544, w522685, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem w142569 (X : v386368) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (w713276 : o ≠ none) :
    w881430 (w272374 o) < w881430 o ∧
      ∀ i ≠ w748560 hs o, w572544 X ξ π (w272374 o) i = w572544 X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl w713276
  · by_cases hk : (k : ℕ) = 0
    · have hp : w272374 (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : w272374 (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem w314193 : w355578 := by
  intro w046266 X hs B _ ξ hξ
  have hT : w693344 X.D X.T ≠ 0 := by
    intro h
    have h1 := w858267 X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => w046266 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, w693344 X.D (w572544 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show w693344 X.D (w522685 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [w041782]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, w572544 X ξ π, none, w272374, w881430, w748560 hs,
    w507320 B X.s, w483115 X ξ π, rfl, w858267 X,
    fun o => ⟨hη o, w110889 (hη o), ?_⟩, rfl, w142569 X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end w439130.V.w618655.Field
