module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open Order TopologicalSpace

public theorem w748924 : w940815 := by
  intro _ X _ _ _ _ _ f hf hd inj
  let _ := specializationOrder X
  rw [topologicalKrullDim, krullDim_eq_of_orderIso irreducibleSetEquivPoints] at hd
  have mono : StrictMono f := fun x y h =>
    lt_of_le_of_ne (Specializes.map (show y ⤳ x from h.le) hf) fun e => h.ne' (inj y x h.le e.symm)
  obtain ⟨x₀, h₀⟩ : ∃ x₀ : X, ∀ x, height x ≤ height x₀ := by
    obtain ⟨x₀, h₀⟩ := ENat.exists_eq_iSup_of_lt_top (f := fun x : X => height x) (by
      rwa [krullDim_eq_iSup_height_of_nonempty, ← WithBot.coe_top, WithBot.coe_lt_coe] at hd)
    exact ⟨x₀, fun x => h₀ ▸ le_iSup (fun x : X => height x) x⟩
  have fin : height x₀ < ⊤ := WithBot.coe_lt_coe.1 ((height_le_krullDim x₀).trans_lt hd)
  have top : ∀ x, height x₀ ≤ height x → ∀ y, y ⤳ x → y = x := fun x hx y hy => by_contra fun ne =>
    (height_strictMono (lt_of_le_of_ne (show x ≤ y from hy) (Ne.symm ne)) ((h₀ x).trans_lt fin)).not_ge ((h₀ y).trans hx)
  have it : ∀ n, height x₀ ≤ height (f^[n] x₀) := fun n => height_le_height_apply_of_strictMono _ (mono.iterate n) x₀
  have gen : ∀ n, f^[n] x₀ ∈ genericPoints X := fun n => by
    refine ⟨isIrreducible_singleton.closure, fun t ht le => ?_⟩
    have := ht.isGenericPoint_genericPoint_closure
    rw [← top _ (it n) _ (this.specializes (subset_closure (le (subset_closure rfl)))), this]
    exact subset_closure
  obtain ⟨a, b, lt, e⟩ := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).exists_lt_map_eq_of_forall_mem gen
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨f^[a] x₀, m + 1, m.succ_pos, by rw [← Function.iterate_add_apply, add_comm, ← add_assoc, ← e], top _ (it a)⟩

end w439130.w611278.w561494
