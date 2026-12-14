module

public import P.M00513
public import P.M48366
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w867670

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem w738775 (v : v617641) :
    v527728 (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => w177996 p.2 (w927692 v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // w177996 p.2 (w927692 v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((w927692 v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [w177996]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [w177996] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem w510958 (v : v617641) (P : w131897 → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : w131897 → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : w369767 fun o => (P o, R o)) :
    w369767 fun o => (w177996 (P o).2 (w927692 v (lift (P o).1)), w177996 (R o).2 (w927692 v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      v527728 (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => w177996 p.2 (w927692 v (lift p.1))) :=
    fun {a' b'} _ _ => w738775 (a := a') (b := b') v
  have w728137 : v527728 (fun w837989 : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (w177996 w837989.1.2 (w927692 v (lift w837989.1.1)), w177996 w837989.2.2 (w927692 v (lift w837989.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {w837989 : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (w177996 w837989.1.2 (w927692 v (lift w837989.1.1)), w177996 w837989.2.2 (w927692 v (lift w837989.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // w177996 p.2 (w927692 v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // w177996 p.2 (w927692 v (lift p.1)) = y} :=
      { toFun := fun w837989 => (⟨w837989.1.1, congrArg Prod.fst w837989.2⟩, ⟨w837989.1.2, congrArg Prod.snd w837989.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact w723595 w728137 (fun o => (P o, R o)) hPR

end w920300.v173046.w867670
