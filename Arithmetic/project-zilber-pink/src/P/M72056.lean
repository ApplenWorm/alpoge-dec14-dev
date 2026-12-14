module
public import P.M08997
import P.M19127
import P.M54693

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961
namespace w222217

section Lattice
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w536719 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    v089970 M.W (w223589 K e) x = x ∘ e.symm := by
  funext k
  rw [w830422, Finset.sum_eq_single (e.symm k)]
  · simp [w223589]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [w223589, this]
  · simp

theorem w896924 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (w904492.w264436 (U ∘ e)).map (w223589 K e) = w904492.w264436 U := by
  ext y
  rw [v747052.Sub.v501117, w904492.w380618]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [w904492.w380618] at hx
    have := hx (e.symm j)
    simpa [w536719] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [w904492.w380618]
      intro a
      simpa using hy (e a)
    · rw [w536719]
      funext k
      simp

theorem w107445 {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    w904492.w264436 (Sum.elim U V) = (w904492.w264436 U).w530411 (w904492.w264436 V) := by
  ext x
  rw [w904492.w380618, v747052.Sub.w509559, w904492.w380618, w904492.w380618]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem w766646 (V : Unit → M.Sub Unit) : w904492.w264436 V = V () := by
  ext x
  rw [w904492.w380618]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem w340528 {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : w904492.w264436 U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [v747052.Sub.v254729, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w158285 {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.v968609 (U j)) :
    h.W.v968609 (w904492.w264436 U) :=
  w904492.w689281.w739496 hU

theorem w635133 {α : Type} [Fintype α] : h.w445346 (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.w445346
  rw [map_bot, h.deg.w978364, zero_div]

def v867429 (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.v968609 (U j)) → h.w445346 (w904492.w264436 U) = ∑ j, h.w445346 (U j)

theorem w425153 {α : Type} [Fintype α] [IsEmpty α] : v867429 h α := by
  intro U _
  rw [w340528, w635133, Finset.univ_eq_empty, Finset.sum_empty]

theorem w848234 : v867429 h Unit := by
  intro U _
  rw [w766646, Fintype.sum_unique]

theorem w671290 {α β : Type} [Fintype α] [Fintype β] (ha : v867429 h α) (hb : v867429 h β) :
    v867429 h (α ⊕ β) := by
  intro U hU
  have hw1 := w158285 h (U ∘ Sum.inl) fun j => hU _
  have w503105 := w158285 h (U ∘ Sum.inr) fun j => hU _
  calc h.w445346 (w904492.w264436 U) = h.w445346 ((w904492.w264436 (U ∘ Sum.inl)).w530411 (w904492.w264436 (U ∘ Sum.inr))) := by
        rw [← w107445, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.w445346 (U (.inl a)) + ∑ b, h.w445346 (U (.inr b)) := by
        classical
        rw [Ext.w280171 h _ _ hw1 w503105, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.w445346 (U j) := (Fintype.sum_sum_type fun j => h.w445346 (U j)).symm

theorem w429203 {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : v867429 h α) :
    v867429 h β := by
  intro U hU
  classical
  have hw := w158285 h (U ∘ e) fun j => hU _
  calc h.w445346 (w904492.w264436 U) = h.w445346 ((w904492.w264436 (U ∘ e)).map (w223589 L e)) := by rw [w896924]
    _ = h.w445346 (w904492.w264436 (U ∘ e)) := Ext.w756016 h e _ hw
    _ = ∑ a, h.w445346 (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.w445346 (U b) := Equiv.sum_comp e (fun b => h.w445346 (U b))

theorem w054371 : ∀ n : ℕ, v867429 h (Fin n)
  | 0 => w425153 h
  | n + 1 => w429203 h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (w671290 h (w054371 n) (w848234 h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w488049 (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.v968609 (U j)) :
    h.w445346 (w904492.w264436 U) = ∑ j, h.w445346 (U j) :=
  w429203 h (Fintype.equivFin κ).symm (w054371 h _) U hU

end w222217
end w883580.Field
