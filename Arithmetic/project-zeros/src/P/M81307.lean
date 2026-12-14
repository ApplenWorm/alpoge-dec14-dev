module
public import P.M82874

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w567058

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

variable {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)

theorem w276165 {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : v527728 φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem w177099 (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (w109165 e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (w109165 e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (w447213 e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (w109165 e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (w447213 e π)) y i

theorem w988908 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : w131897 → Box Q} {Z : w131897 → Box N}
    (h : w369767 (v908891 B' Z)) (π : Pl) :
    w369767 (v908891 (fun o i => B' o (w109165 e π i)) (fun o i => Z o (w109165 e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (w109165 e π i))) × (∀ i : Fin 2, ZMod (N (w109165 e π i))) :=
    { toFun := fun x => (fun i => x.1 (w109165 e π i), fun i => x.2 (w109165 e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := w177099 e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := w177099 e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact v477383.w723595 (w276165 φ hφ) _ h

end w920300.v307400.w567058
