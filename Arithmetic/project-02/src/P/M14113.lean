import P.M33554
noncomputable section
namespace w439130.w618655.w155241
open w439130.w618655 MvPolynomial w824234 Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem w550190 {b b' : ℕ} {R : (V → ℂ) → Prop} (h : w027625 b R) (le : b ≤ b') : w027625 b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem w318128 {b : ℕ} {R S : (V → ℂ) → Prop} (h : w027625 b R) (e : ∀ y, S y ↔ R y) : w027625 b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem w215393 (L : w088453 G) {b : ℕ} {R S : (V → ℂ) → Prop} (h : w027625 b R) (h' : w027625 b S) :
    w027625 (G (b + 2)) fun y => R y ∧ S y := by
  refine w318128 (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact w550190 h' (Nat.le_add_right _ _)
    · exact w550190 h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem w065416 (L : w088453 G) (u w : V) :
    w027625 (G (w467944 (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  w318128 ((L.zero Bool (X true - X false) _ le_rfl).w876644 fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def v036057 {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def w965502 {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem w629807 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (v036057 n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold v036057
  rw [dif_pos hi]
  cases w573381 : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j w573381

theorem w549569 (L : w088453 G) {W : Type} {n b : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, w027625 b (T j)) (hb : G 0 ≤ b) (i : Fin n) : w027625 b (w965502 v T i) := by
  show w027625 b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact w550190 (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact w550190 (L.pure _ True 0) hb
    | inr j => exact (hT j).w876644 (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem w748274 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (w573381 : v i = some (.inr j)) :
    w965502 v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold w965502
  rw [w573381]
  exact Iff.of_eq (congrArg (T j) e)

theorem w264781 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    w965502 v T i (Sum.elim y u) := by
  cases w573381 : v i with
  | none => simp [w965502, w573381]
  | some s =>
    cases s with
    | inl k => simp [w965502, w573381]
    | inr j => exact (w748274 w573381).2 (h j w573381)

end w439130.w618655.w155241
