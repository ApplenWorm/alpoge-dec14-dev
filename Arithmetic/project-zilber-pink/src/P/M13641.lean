module
public import P.M97165
public import P.M44795
public import P.M49789
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Cone.w400208
open w357961 w357961.w080701

theorem w794205 {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : w131897 → Γ} (hE : w369767 E) :
    ∃ w056248 : ℕ → w131897 → Γ, w056248 0 = E ∧ w115140.w095390 w056248 := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset v642603 => w565168.w890656 Γ I
  choose F J hdisj hunif w578199 using fr
  let acc : ℕ → Finset v642603 := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let w056248 : ℕ → w131897 → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset v642603 := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (w056248 k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact w578199 (acc k)
  have hu : ∀ k, w369767 (w056248 k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨w056248, rfl, ?_⟩
  intro σ _ _ i
  refine w834876.2 ⟨fun α => hu (i α),
    w063112.w902886 (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end w883580.Cone.w400208
