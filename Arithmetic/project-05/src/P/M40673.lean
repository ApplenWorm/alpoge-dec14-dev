module

public import P.M25584

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B V : Type} {D : w974874 B}

def w986322 (D : w974874 B) : Q D → v297605 := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.w392221 j)) D.w555256)

open Classical in
def w764941 (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem w760929 (v : V) : (Sum.inl v : V ⊕ Q D) ∉ w764941 V r := by simp [w764941]
@[simp] theorem w049142 {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ w764941 V r ↔ r q := by simp [w764941]

theorem w561410 (h : ∀ q, r q → r' q) : w764941 V r ⊆ w764941 V r' := by
  rintro (v | q) hp
  · exact absurd hp (w760929 v)
  · exact w049142.2 (h q (w049142.1 hp))

theorem w823426 (y : V → v297605) : D.w357705 y '' (w764941 V r : Finset _) = w986322 D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (w760929 v)
    · exact ⟨q, w049142.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, w049142.2 hq, rfl⟩

theorem w559845 (r : Q D → Prop) : Bornology.IsBounded (w986322 D '' {q | r q}) := (Set.toFinite _).isBounded

theorem w711922 (b : B) : Bornology.IsBounded (D.v048733 b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem w002292 (b : B) : w986322 D '' {q | q.isLeft ∧ v253188 D q = b} = D.v048733 b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem w498748 (j : D.J) : w772680 (w986322 D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.v725453 j := by
  rw [w974874.v725453, ← w646768, w661398]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem w971940 (q₀ : Q D) : w772680 (w986322 D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, w809100]

theorem w733656 [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀) (i : D.C) :
    w772680 (w986322 D '' {q | w345442 D q = some i}) ≤ w772680 (D.pos '' {a | D.w263723 a = some i}) := by
  refine w217900 ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.w392221 j, (hD.w434994 j).trans hq, rfl⟩
  · exact nomatch hq

theorem w378221 [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀) {b : B} (h : ∀ q, r q → v253188 D q = b) :
    w772680 (w986322 D '' {q | r q}) ≤ w772680 (D.v048733 b) := by
  rw [← w307519 (w711922 b)]
  refine w217900 ?_ (isBounded_convexHull.2 (w711922 b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.w392221 j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.w839152 j

end w357961.v174784.w891550
