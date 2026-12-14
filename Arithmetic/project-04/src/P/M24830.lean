module
public import P.M11526

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem w355711 {H : Subgroup (GL (Fin 2) (ZMod p))} {g : GL (Fin 2) (ZMod p)} :
    g ∈ H ⊔ Subgroup.zpowers (-1) ↔ g ∈ H ∨ -g ∈ H := by
  constructor
  · intro hg
    let K : Subgroup (GL (Fin 2) (ZMod p)) :=
      { carrier := {x | x ∈ H ∨ -x ∈ H}
        one_mem' := Or.inl H.one_mem
        mul_mem' := by
          rintro a b (ha | ha) (hb | hb)
          · exact Or.inl (H.mul_mem ha hb)
          · exact Or.inr (by simpa [mul_neg] using H.mul_mem ha hb)
          · exact Or.inr (by simpa [neg_mul] using H.mul_mem ha hb)
          · exact Or.inl (by simpa using H.mul_mem ha hb)
        inv_mem' := by
          rintro a (ha | ha)
          · exact Or.inl (H.inv_mem ha)
          · exact Or.inr (by simpa [inv_neg] using H.inv_mem ha) }
    have hle : H ⊔ Subgroup.zpowers (-1) ≤ K := by
      refine sup_le (fun x hx => Or.inl hx) ?_
      rw [Subgroup.zpowers_le]
      exact Or.inr (by simp)
    exact hle hg
  · rintro (hg | hg)
    · exact Subgroup.mem_sup_left hg
    · have hg' : g = -g * (-1) := by simp
      rw [hg']
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

theorem w541348 (hT : w912795) (hp : 5 ≤ p)
    {G : Subgroup (GL (Fin 2) (ZMod p))}
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G ∨ -(g : GL (Fin 2) (ZMod p)) ∈ G) :
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G := by
  refine w462084 hT hp G ?_
  set S := (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range
  have hneg : (-1 : GL (Fin 2) (ZMod p)) ∈ S := ⟨-1, Units.ext (by simp)⟩
  have hcover : ∀ x : S, (x : GL (Fin 2) (ZMod p)) ∈ G ∨ -(x : GL (Fin 2) (ZMod p)) ∈ G := by
    rintro ⟨_, g, rfl⟩
    exact h g
  have h2 : G.relIndex S ≤ 2 := by
    rw [Subgroup.relIndex]
    let s : S := ⟨-1, hneg⟩
    let f : Bool → S ⧸ G.subgroupOf S := fun b =>
      if b then (s : S ⧸ G.subgroupOf S) else ((1 : S) : S ⧸ G.subgroupOf S)
    have hf : Function.Surjective f := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H x =>
        rcases hcover x with hx | hx
        · refine ⟨false, ?_⟩
          simp only [f, Bool.false_eq_true, ite_false]
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          simpa using hx
        · refine ⟨true, ?_⟩
          simp only [f, ite_true]
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          simpa [s] using hx
    exact (Nat.card_le_card_of_surjective f hf).trans_eq (by simp)
  omega

end w387988.v622112
