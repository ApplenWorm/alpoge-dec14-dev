module
public import P.M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w297494

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

open w357961.w080701.w063112 in
private theorem w617792 {Γ : Type} (c₀ : Γ) : H (fun _ : w131897 => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [w147101 (fun _ => hc)]
    simp
  · rw [w030168 (fun _ => hc)]
    simp

open w357961.w080701.w063112 in
theorem w899047 {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → w131897 → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.v361912 h
  let M : Finset ι → w131897 → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, w617792]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have w990265 : w704569 (M (insert i s)) (v908891 (M s) (Λ i)) := by
        intro ω ω' w673705
        simp only [v908891, Prod.mk.injEq] at w673705
        obtain ⟨h1, h2⟩ := w673705
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (v908891 (M s) (Λ i)) := w899499 (Loc.v908891 (hM s) (h i)) w990265
        _ ≤ H (M s) + H (Λ i) := w011795 (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have w990265 : w704569 (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' w673705
    funext i
    have := congrFun w673705 i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := w899499 (hM _) w990265
    _ ≤ ∑ i, H (Λ i) := key _

end w920300.v307400.w761928.w297494
