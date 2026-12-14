module
public import P.M66245
public import P.M27337

@[expose] public section

namespace w439130.V.w618655.Field
open w439130.V.w972680
open Fintype (card)

private theorem w514204 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem w483115 (X : v386368) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    w572544 X ξ π o i = X.T i ∨ ∃ b j, w572544 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change w522685 X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, w522685 X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold w522685
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem w142569 (X : v386368) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    w881430 (w272374 (some (b, k))) < w881430 (some (b, k)) ∧
      ∀ i ≠ w748560 hs (some (b, k)),
        w572544 X ξ π (w272374 (some (b, k))) i = w572544 X ξ π (some (b, k)) i := by
  have w713276 : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [w272374, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [w713276 i hi]; omega)).symm
  · rw [w272374, ite_eq_right hk]
    refine ⟨by simp only [w881430]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), w713276 i hi]

theorem w314193 : w355578 := by
  intro w046266 X hs B _ ξ hξ
  have hT : w693344 X.D X.T ≠ 0 := fun h => by
    simpa [h] using w858267 X
  choose π hπ using fun b => w046266 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, w693344 X.D (w572544 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change w693344 X.D (w522685 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [w041782]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, w572544 X ξ π, none, w272374, w881430,
    w748560 hs, w514204 B X.s, w483115 X ξ π, rfl, w858267 X,
    fun o => ⟨hη o, w110889 (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) w713276
    · exact absurd rfl w713276
    · exact w142569 X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end w439130.V.w618655.Field
