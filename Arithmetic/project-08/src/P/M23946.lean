module
public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.v878938
open w313156 Height Finset

theorem w078653 : w872462 := by
  intro ι B F _ _ _ _ _ β x m y _ hy hx
  classical
  let S := {b : B // ∃ l, β l = b ∧ x l = 1}
  have one : ∀ a : S, ∃ l : {l // β l = a.1}, x l = 1 := fun a =>
    let ⟨l, hl, h1⟩ := a.2
    ⟨⟨l, hl⟩, h1⟩
  choose o ho using one
  let z : (a : S) → {l // β l = a.1} → F := fun _ l => x l
  have hz : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h (o a)
    simp [z, ho] at this
  have key : ∀ j : y.support, ∃ I : (a : S) → {l // β l = a.1}, y j = ∏ a, z a (I a) := by
    rintro ⟨j, hj⟩
    rcases hy j with h | ⟨l, h⟩
    · exact ⟨o, by simp [h, z, ho]⟩
    · have hl : x l ≠ 0 := h ▸ hj
      obtain ⟨l', hb, h1⟩ := hx l hl
      let a₀ : S := ⟨β l, l', hb, h1⟩
      refine ⟨fun a => if h : a = a₀ then ⟨l, by rw [h]⟩ else o a, ?_⟩
      rw [Finset.prod_eq_single a₀]
      · simp [z, h]
      · intro a _ ha
        simp [ha, z, ho]
      · simp
  choose f hf using key
  calc logHeight y = logHeight fun j : y.support => y j := logHeight_eq_logHeight_restrict_support y
    _ = logHeight ((fun I : (a : S) → {l // β l = a.1} => ∏ a, z a (I a)) ∘ f) := by
      congr 1
      ext j
      exact hf j
    _ ≤ logHeight fun I : (a : S) → {l // β l = a.1} => ∏ a, z a (I a) := logHeight_comp_le _ _
    _ = ∑ a, logHeight (z a) := logHeight_fun_prod_eq hz
    _ = ∑ b ∈ univ.filter fun b => ∃ l, β l = b ∧ x l = 1, w485692 β x b :=
      (Finset.sum_subtype _ (fun b => by simp) (fun b => w485692 β x b)).symm
    _ ≤ ∑ b, w485692 β x b :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => logHeight_nonneg _

end w439130.V.v878938
